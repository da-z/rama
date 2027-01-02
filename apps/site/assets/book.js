/* The Rama Programming Language: client interactivity
 * Zero external dependencies. Powers theme switching, collapsible/resizable sidebar,
 * live /api/search, static search-index.json fallback, keyboard shortcuts, copy buttons,
 * and Rama syntax highlighting.
 */
(function () {
    "use strict";

    var THEMES = ["light", "paper", "coal", "navy", "ayu"];
    var html = document.documentElement;

    function isValidTheme(t) {
        return THEMES.indexOf(t) >= 0;
    }

    function applyTheme(t, persist) {
        if (!isValidTheme(t)) t = "light";
        THEMES.forEach(function (k) { html.classList.remove(k); });
        html.classList.add(t);
        if (persist) {
            try { localStorage.setItem("rama-book-theme", t); } catch (e) {}
        }
        document.querySelectorAll("[data-theme-choice]").forEach(function (btn) {
            var active = btn.getAttribute("data-theme-choice") === t;
            btn.classList.toggle("theme-selected", active);
            btn.setAttribute("aria-checked", active ? "true" : "false");
        });
    }

    var sidebarEl = document.getElementById("sidebar");
    var toggleBtn = document.getElementById("sidebar-toggle");

    function syncSidebarA11y() {
        var open = html.classList.contains("sidebar-visible");
        if (toggleBtn) toggleBtn.setAttribute("aria-expanded", open ? "true" : "false");
        if (sidebarEl) {
            sidebarEl.setAttribute("aria-hidden", open ? "false" : "true");
            sidebarEl.inert = !open;
        }
    }

    function setSidebar(open, persist) {
        html.classList.toggle("sidebar-visible", open);
        syncSidebarA11y();
        if (persist) {
            try { localStorage.setItem("rama-book-sidebar", open ? "visible" : "hidden"); } catch (e) {}
        }
    }

    syncSidebarA11y();

    if (toggleBtn) {
        toggleBtn.addEventListener("click", function () {
            setSidebar(!html.classList.contains("sidebar-visible"), true);
        });
    }
    var backdrop = document.getElementById("sidebar-backdrop");
    if (backdrop) {
        backdrop.addEventListener("click", function () {
            setSidebar(false, false);
            if (toggleBtn) toggleBtn.focus();
        });
    }

    // Sidebar drag-resize handle (clamped to avoid colliding with wide nav chevrons)
    var resizeHandle = document.getElementById("sidebar-resize-handle");
    if (resizeHandle) {
        var dragging = false;
        resizeHandle.addEventListener("mousedown", function (e) {
            dragging = true;
            e.preventDefault();
        });
        window.addEventListener("mousemove", function (e) {
            if (!dragging) return;
            var w = Math.max(220, Math.min(360, e.clientX));
            html.style.setProperty("--sidebar-target-width", w + "px");
        });
        window.addEventListener("mouseup", function () { dragging = false; });
    }

    // Scroll active sidebar link into view cleanly
    var activeNav = document.querySelector(".sidebar a.active");
    if (activeNav && typeof activeNav.scrollIntoView === "function") {
        activeNav.scrollIntoView({ block: "nearest" });
    }

    // Theme picker popup
    var themeBtn = document.getElementById("theme-toggle");
    var themePopup = document.getElementById("theme-list");

    function closeThemeMenu(restoreFocus) {
        if (!themePopup || themePopup.classList.contains("hidden")) return false;
        themePopup.classList.add("hidden");
        if (themeBtn) {
            themeBtn.setAttribute("aria-expanded", "false");
            if (restoreFocus) themeBtn.focus();
        }
        return true;
    }

    if (themeBtn && themePopup) {
        themeBtn.addEventListener("click", function (e) {
            e.stopPropagation();
            var hidden = themePopup.classList.toggle("hidden");
            themeBtn.setAttribute("aria-expanded", hidden ? "false" : "true");
        });
        themePopup.querySelectorAll("[data-theme-choice]").forEach(function (btn) {
            btn.addEventListener("click", function () {
                applyTheme(btn.getAttribute("data-theme-choice"), true);
                closeThemeMenu(true);
            });
        });
        document.addEventListener("click", function (e) {
            if (!themePopup.contains(e.target) && e.target !== themeBtn) {
                closeThemeMenu(false);
            }
        });
    }

    // Sync initial theme menu checkmark without locking prefers-color-scheme into localStorage
    var activeTheme = null;
    for (var ti = 0; ti < THEMES.length; ti++) {
        if (html.classList.contains(THEMES[ti])) {
            activeTheme = THEMES[ti];
            break;
        }
    }
    applyTheme(activeTheme || "light", false);

    // Follow OS theme changes when the reader has not explicitly chosen a theme
    if (window.matchMedia) {
        var mq = window.matchMedia("(prefers-color-scheme: dark)");
        var onPrefChange = function (ev) {
            var saved = null;
            try { saved = localStorage.getItem("rama-book-theme"); } catch (e) {}
            if (!isValidTheme(saved)) {
                applyTheme(ev.matches ? "navy" : "light", false);
            }
        };
        if (typeof mq.addEventListener === "function") {
            mq.addEventListener("change", onPrefChange);
        }
    }

    // Search drawer + live /api/search with AbortController + sequence guard + safe DOM highlighting
    var searchBtn = document.getElementById("search-toggle");
    var searchWrap = document.getElementById("search-wrapper");
    var searchInput = document.getElementById("searchbar");
    var searchHeader = document.getElementById("searchresults-header");
    var searchList = document.getElementById("searchresults");
    var searchTimer = null;
    var searchSeq = 0;
    var searchAbort = null;
    var basePath = html.getAttribute("data-base-path") || "";
    var isStaticSite = html.getAttribute("data-static-site") === "1";
    var staticIndexPromise = null;

    function renderSearchResults(q, items, truncated) {
        searchList.textContent = "";
        if (items.length === 0) {
            searchHeader.textContent = 'No matches for "' + q + '".';
            searchList.classList.add("hidden");
            return;
        }
        var label = truncated
            ? 'Showing first ' + items.length + ' matches for "' + q + '":'
            : items.length + " matching page" + (items.length === 1 ? "" : "s") + ' for "' + q + '":';
        searchHeader.textContent = label;
        items.forEach(function (it) {
            var li = document.createElement("li");
            var a = document.createElement("a");
            var href = String(it.url || "#");
            var safeHref = href.charAt(0) === "/" && href.charAt(1) !== "/" && href.charAt(1) !== "\\" ? href : "#";
            a.setAttribute("href", safeHref);
            var tSpan = document.createElement("span");
            tSpan.className = "search-title";
            appendHighlighted(tSpan, it.title, q);
            var sSpan = document.createElement("span");
            sSpan.className = "search-snippet";
            appendHighlighted(sSpan, it.snippet, q);
            a.appendChild(tSpan);
            a.appendChild(sSpan);
            li.appendChild(a);
            searchList.appendChild(li);
        });
        searchList.classList.remove("hidden");
    }

    function loadStaticIndex() {
        if (!staticIndexPromise) {
            staticIndexPromise = fetch(basePath + "/search-index.json")
                .then(function (r) {
                    if (!r.ok) throw new Error("status " + r.status);
                    return r.json();
                })
                .then(function (docs) {
                    return docs.map(function (d) {
                        var title = String(d.title || "");
                        var text = String(d.text || "");
                        return {
                            title: title,
                            titleLower: title.toLowerCase(),
                            url: d.url,
                            text: text,
                            textLower: text.toLowerCase()
                        };
                    });
                })
                .catch(function (err) {
                    staticIndexPromise = null;
                    throw err;
                });
        }
        return staticIndexPromise;
    }

    function makeStaticSnippet(text, hit) {
        var lo = hit > 55 ? hit - 55 : 0;
        var hi = Math.min(text.length, hit + 115);
        var slice = text.slice(lo, hi).replace(/[#`*\r\n\t]+/g, " ").replace(/\s+/g, " ").trim();
        return (lo > 0 ? "..." : "") + slice + (hi < text.length ? "..." : "");
    }

    function runStaticSearch(q, mySeq) {
        loadStaticIndex()
            .then(function (docs) {
                if (mySeq !== searchSeq) return;
                var lq = q.toLowerCase();
                var results = [];
                var truncated = false;
                for (var i = 0; i < docs.length; i++) {
                    var d = docs[i];
                    var thit = d.titleLower.indexOf(lq);
                    var mhit = d.textLower.indexOf(lq);
                    if (thit < 0 && mhit < 0) continue;
                    if (results.length >= 15) {
                        truncated = true;
                        break;
                    }
                    results.push({
                        title: d.title,
                        url: d.url,
                        snippet: makeStaticSnippet(d.text, mhit >= 0 ? mhit : 0)
                    });
                }
                renderSearchResults(q, results, truncated);
            })
            .catch(function () {
                if (mySeq !== searchSeq) return;
                searchHeader.textContent = "Search index unavailable.";
            });
    }

    function openSearch(focus) {
        if (!searchWrap) return;
        searchWrap.classList.remove("hidden");
        if (searchBtn) searchBtn.setAttribute("aria-expanded", "true");
        if (focus && searchInput) {
            searchInput.focus();
            searchInput.select();
        }
    }

    function closeSearch(restoreFocus) {
        if (!searchWrap || searchWrap.classList.contains("hidden")) return false;
        searchWrap.classList.add("hidden");
        if (searchBtn) {
            searchBtn.setAttribute("aria-expanded", "false");
            if (restoreFocus) searchBtn.focus();
        }
        return true;
    }

    function appendHighlighted(parent, text, query) {
        var raw = String(text || "");
        var q = query.trim();
        if (q.length < 2) {
            parent.appendChild(document.createTextNode(raw));
            return;
        }
        var lowerRaw = raw.toLowerCase();
        var lowerQ = q.toLowerCase();
        var pos = 0;
        var idx = lowerRaw.indexOf(lowerQ, pos);
        while (idx >= 0) {
            if (idx > pos) {
                parent.appendChild(document.createTextNode(raw.slice(pos, idx)));
            }
            var mk = document.createElement("mark");
            mk.textContent = raw.slice(idx, idx + q.length);
            parent.appendChild(mk);
            pos = idx + q.length;
            idx = lowerRaw.indexOf(lowerQ, pos);
        }
        if (pos < raw.length) {
            parent.appendChild(document.createTextNode(raw.slice(pos)));
        }
    }

    function runSearch(q) {
        q = q.trim();
        if (!searchHeader || !searchList) return;
        searchSeq += 1;
        var mySeq = searchSeq;
        if (searchAbort) {
            searchAbort.abort();
            searchAbort = null;
        }
        if (q.length < 2) {
            searchHeader.textContent = "Type at least 2 characters to search the book, tutorials, and extensions.";
            searchList.textContent = "";
            searchList.classList.add("hidden");
            return;
        }
        searchHeader.textContent = "Searching...";
        if (isStaticSite) {
            runStaticSearch(q, mySeq);
            return;
        }
        var ctrl = (typeof AbortController === "function") ? new AbortController() : null;
        searchAbort = ctrl;
        var opts = ctrl ? { signal: ctrl.signal } : {};
        fetch(basePath + "/api/search?q=" + encodeURIComponent(q), opts)
            .then(function (r) {
                if (!r.ok) throw new Error("status " + r.status);
                return r.json();
            })
            .then(function (data) {
                if (mySeq !== searchSeq) return;
                renderSearchResults(q, (data && data.results) || [], Boolean(data && data.truncated));
            })
            .catch(function (err) {
                if (mySeq !== searchSeq || (err && err.name === "AbortError")) return;
                runStaticSearch(q, mySeq);
            });
    }

    if (searchBtn) {
        searchBtn.addEventListener("click", function () {
            if (searchWrap && !searchWrap.classList.contains("hidden")) {
                closeSearch(false);
            } else {
                openSearch(true);
            }
        });
    }

    if (searchInput) {
        searchInput.addEventListener("input", function () {
            clearTimeout(searchTimer);
            var val = searchInput.value;
            searchTimer = setTimeout(function () { runSearch(val); }, 120);
        });
    }

    // Keyboard shortcuts help dialog with focus management and focus trap
    var helpBtn = document.getElementById("help-toggle");
    var helpOverlay = document.getElementById("help-overlay");
    var helpClose = document.getElementById("help-close");

    function setHelp(open, restoreFocus) {
        if (!helpOverlay) return false;
        var wasOpen = !helpOverlay.classList.contains("hidden");
        helpOverlay.classList.toggle("hidden", !open);
        if (helpBtn) helpBtn.setAttribute("aria-expanded", open ? "true" : "false");
        if (open && helpClose) {
            helpClose.focus();
        } else if (!open && wasOpen && restoreFocus && helpBtn) {
            helpBtn.focus();
        }
        return wasOpen && !open;
    }

    if (helpBtn) {
        helpBtn.addEventListener("click", function () {
            setHelp(helpOverlay && helpOverlay.classList.contains("hidden"), true);
        });
    }
    if (helpClose) {
        helpClose.addEventListener("click", function () { setHelp(false, true); });
    }
    if (helpOverlay) {
        helpOverlay.addEventListener("click", function (e) {
            if (e.target === helpOverlay) setHelp(false, true);
        });
    }

    // Global keyboard navigation (matching The Rust Book)
    document.addEventListener("keydown", function (e) {
        if (e.altKey || e.ctrlKey || e.metaKey) return;
        var tag = (e.target && e.target.tagName) ? e.target.tagName.toLowerCase() : "";
        var inInput = tag === "input" || tag === "textarea" || tag === "select";

        if (helpOverlay && !helpOverlay.classList.contains("hidden") && e.key === "Tab") {
            e.preventDefault();
            if (helpClose) helpClose.focus();
            return;
        }

        if (e.key === "Escape") {
            if (setHelp(false, true)) return;
            if (closeThemeMenu(true)) return;
            if (closeSearch(true)) return;
            if (window.innerWidth < 900 && html.classList.contains("sidebar-visible")) {
                setSidebar(false, false);
                if (toggleBtn) toggleBtn.focus();
            }
            return;
        }
        if (inInput) return;

        if (e.key === "s" || e.key === "S" || e.key === "/") {
            e.preventDefault();
            openSearch(true);
        } else if (e.key === "?") {
            e.preventDefault();
            setHelp(helpOverlay && helpOverlay.classList.contains("hidden"), true);
        } else if (e.key === "ArrowLeft") {
            var prev = document.querySelector("link[rel='prev']");
            if (prev && prev.href) window.location.href = prev.href;
        } else if (e.key === "ArrowRight") {
            var next = document.querySelector("link[rel='next']");
            if (next && next.href) window.location.href = next.href;
        }
    });

    // Copy buttons on code blocks with secure-context and legacy fallback
    function copyText(txt) {
        if (navigator.clipboard && navigator.clipboard.writeText) {
            return navigator.clipboard.writeText(txt);
        }
        return new Promise(function (resolve, reject) {
            try {
                var ta = document.createElement("textarea");
                ta.value = txt;
                ta.setAttribute("readonly", "");
                ta.style.position = "fixed";
                ta.style.left = "-9999px";
                document.body.appendChild(ta);
                ta.select();
                var ok = document.execCommand("copy");
                document.body.removeChild(ta);
                if (ok) resolve(); else reject(new Error("copy failed"));
            } catch (err) {
                reject(err);
            }
        });
    }

    // The print button leads to the whole book on one page, and `#print` opens the print dialog there.
    function printBook() {
        if (window.location.hash !== "#print") return;
        window.history.replaceState(null, "", window.location.pathname + window.location.search);
        window.print();
    }
    window.addEventListener("load", printBook);
    window.addEventListener("hashchange", printBook);

    document.querySelectorAll(".copy-btn").forEach(function (btn) {
        btn.addEventListener("click", function () {
            var block = btn.closest(".code-block, .setup-panel");
            var code = block ? block.querySelector("pre code") : null;
            if (!code) return;
            var txt = code.textContent || "";
            copyText(txt).then(function () {
                btn.textContent = "Copied";
                setTimeout(function () { btn.textContent = "Copy"; }, 1400);
            }).catch(function () {
                btn.textContent = "Copy failed";
                setTimeout(function () { btn.textContent = "Copy"; }, 1600);
            });
        });
    });

    // Tabs of the box for installing: click, or the arrow keys
    var setupTabs = Array.prototype.slice.call(document.querySelectorAll(".setup-tabs [role=tab]"));
    function showSetup(tab) {
        setupTabs.forEach(function (t) {
            var on = t === tab;
            t.setAttribute("aria-selected", on ? "true" : "false");
            t.tabIndex = on ? 0 : -1;
            document.getElementById(t.getAttribute("aria-controls")).hidden = !on;
        });
    }
    setupTabs.forEach(function (tab, i) {
        tab.addEventListener("click", function () { showSetup(tab); });
        tab.addEventListener("keydown", function (e) {
            if (e.key !== "ArrowRight" && e.key !== "ArrowLeft") return;
            var next = setupTabs[(i + 1) % setupTabs.length];
            showSetup(next);
            next.focus();
        });
    });

    function escHtml(s) {
        return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
    }
})();
