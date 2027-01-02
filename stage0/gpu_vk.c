#include "rama.h"
#include <dlfcn.h>

// =============================================================================
// Headless Vulkan 1.1+ Compute Runner (Dynamic dlopen of libvulkan.so.1)
// Zero GUI windows, zero link-time Vulkan dependency, zero external shaders.
// Selects discrete GPU first (NVIDIA GeForce RTX 5080 on this host), compiles
// homoiconic Rama CodeNode directly to SPIR-V 1.3 words, and executes on GPU.
// =============================================================================

// Minimal ABI-exact Vulkan 1.1+ types and constants (no external headers required)
typedef uint32_t VkFlags;
typedef uint64_t VkDeviceSize;
typedef int32_t VkResult;
typedef void *VkInstance;
typedef void *VkPhysicalDevice;
typedef void *VkDevice;
typedef void *VkQueue;
typedef void *VkCommandPool;
typedef void *VkCommandBuffer;
typedef uint64_t VkBuffer;
typedef uint64_t VkDeviceMemory;
typedef uint64_t VkShaderModule;
typedef uint64_t VkDescriptorSetLayout;
typedef uint64_t VkPipelineLayout;
typedef uint64_t VkPipeline;
typedef uint64_t VkDescriptorPool;
typedef uint64_t VkDescriptorSet;
typedef uint64_t VkFence;

#define VK_SUCCESS 0
#define VK_API_VERSION_1_1 ((1U << 22) | (1U << 12))
#define VK_STRUCTURE_TYPE_APPLICATION_INFO 0
#define VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO 1
#define VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO 2
#define VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO 3
#define VK_STRUCTURE_TYPE_SUBMIT_INFO 4
#define VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO 5
#define VK_STRUCTURE_TYPE_FENCE_CREATE_INFO 8
#define VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO 12
#define VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO 16
#define VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO 18
#define VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO 29
#define VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO 30
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO 32
#define VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO 33
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO 34
#define VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET 35
#define VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO 39
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO 40
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO 42

#define VK_QUEUE_COMPUTE_BIT 0x00000002U
#define VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU 2U
#define VK_BUFFER_USAGE_STORAGE_BUFFER_BIT 0x00000020U
#define VK_SHARING_MODE_EXCLUSIVE 0U
#define VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT 0x00000002U
#define VK_MEMORY_PROPERTY_HOST_COHERENT_BIT 0x00000004U
#define VK_DESCRIPTOR_TYPE_STORAGE_BUFFER 7U
#define VK_SHADER_STAGE_COMPUTE_BIT 0x00000020U
#define VK_PIPELINE_BIND_POINT_COMPUTE 1U
#define VK_COMMAND_BUFFER_LEVEL_PRIMARY 0U
#define VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT 0x00000001U

typedef struct { uint32_t sType; const void *pNext; const char *pApplicationName; uint32_t applicationVersion; const char *pEngineName; uint32_t engineVersion; uint32_t apiVersion; } VkApplicationInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; const VkApplicationInfo *pApplicationInfo; uint32_t enabledLayerCount; const char *const *ppEnabledLayerNames; uint32_t enabledExtensionCount; const char *const *ppEnabledExtensionNames; } VkInstanceCreateInfo;
typedef struct { uint32_t apiVersion; uint32_t driverVersion; uint32_t vendorID; uint32_t deviceID; uint32_t deviceType; char deviceName[256]; uint8_t pipelineCacheUUID[16]; uint8_t rest[1024]; } VkPhysicalDeviceProperties;
typedef struct { VkFlags queueFlags; uint32_t queueCount; uint32_t timestampValidBits; uint32_t minImageTransferGranularity[3]; } VkQueueFamilyProperties;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t queueFamilyIndex; uint32_t queueCount; const float *pQueuePriorities; } VkDeviceQueueCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t queueCreateInfoCount; const VkDeviceQueueCreateInfo *pQueueCreateInfos; uint32_t enabledLayerCount; const char *const *ppEnabledLayerNames; uint32_t enabledExtensionCount; const char *const *ppEnabledExtensionNames; const void *pEnabledFeatures; } VkDeviceCreateInfo;
typedef struct { VkFlags propertyFlags; uint32_t heapIndex; } VkMemoryType;
typedef struct { VkDeviceSize size; VkFlags flags; } VkMemoryHeap;
typedef struct { uint32_t memoryTypeCount; VkMemoryType memoryTypes[32]; uint32_t memoryHeapCount; VkMemoryHeap memoryHeaps[16]; } VkPhysicalDeviceMemoryProperties;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; VkDeviceSize size; VkFlags usage; uint32_t sharingMode; uint32_t queueFamilyIndexCount; const uint32_t *pQueueFamilyIndices; } VkBufferCreateInfo;
typedef struct { VkDeviceSize size; VkDeviceSize alignment; uint32_t memoryTypeBits; } VkMemoryRequirements;
typedef struct { uint32_t sType; const void *pNext; VkDeviceSize allocationSize; uint32_t memoryTypeIndex; } VkMemoryAllocateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; size_t codeSize; const uint32_t *pCode; } VkShaderModuleCreateInfo;
typedef struct { uint32_t binding; uint32_t descriptorType; uint32_t descriptorCount; VkFlags stageFlags; const void *pImmutableSamplers; } VkDescriptorSetLayoutBinding;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t bindingCount; const VkDescriptorSetLayoutBinding *pBindings; } VkDescriptorSetLayoutCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t setLayoutCount; const VkDescriptorSetLayout *pSetLayouts; uint32_t pushConstantRangeCount; const void *pPushConstantRanges; } VkPipelineLayoutCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; VkFlags stage; VkShaderModule module; const char *pName; const void *pSpecializationInfo; } VkPipelineShaderStageCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; VkPipelineShaderStageCreateInfo stage; VkPipelineLayout layout; VkPipeline basePipelineHandle; int32_t basePipelineIndex; } VkComputePipelineCreateInfo;
typedef struct { uint32_t type; uint32_t descriptorCount; } VkDescriptorPoolSize;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t maxSets; uint32_t poolSizeCount; const VkDescriptorPoolSize *pPoolSizes; } VkDescriptorPoolCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkDescriptorPool descriptorPool; uint32_t descriptorSetCount; const VkDescriptorSetLayout *pSetLayouts; } VkDescriptorSetAllocateInfo;
typedef struct { VkBuffer buffer; VkDeviceSize offset; VkDeviceSize range; } VkDescriptorBufferInfo;
typedef struct { uint32_t sType; const void *pNext; VkDescriptorSet dstSet; uint32_t dstBinding; uint32_t dstArrayElement; uint32_t descriptorCount; uint32_t descriptorType; const void *pImageInfo; const VkDescriptorBufferInfo *pBufferInfo; const void *pTexelBufferView; } VkWriteDescriptorSet;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; uint32_t queueFamilyIndex; } VkCommandPoolCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkCommandPool commandPool; uint32_t level; uint32_t commandBufferCount; } VkCommandBufferAllocateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; const void *pInheritanceInfo; } VkCommandBufferBeginInfo;
typedef struct { uint32_t sType; const void *pNext; uint32_t waitSemaphoreCount; const void *pWaitSemaphores; const VkFlags *pWaitDstStageMask; uint32_t commandBufferCount; const VkCommandBuffer *pCommandBuffers; uint32_t signalSemaphoreCount; const void *pSignalSemaphores; } VkSubmitInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; } VkFenceCreateInfo;

typedef struct {
    bool initialized;
    bool available;
    void *lib;
    VkInstance instance;
    VkPhysicalDevice phys;
    VkDevice device;
    VkQueue queue;
    VkCommandPool cmd_pool;
    VkDescriptorSetLayout ds_layout;
    VkPipelineLayout pipe_layout;
    uint32_t queue_family;
    VkPhysicalDeviceMemoryProperties mem_props;
    char device_name[256];

    // Function pointers
    VkResult (*vkCreateInstance)(const VkInstanceCreateInfo *, const void *, VkInstance *);
    void (*vkDestroyInstance)(VkInstance, const void *);
    VkResult (*vkEnumeratePhysicalDevices)(VkInstance, uint32_t *, VkPhysicalDevice *);
    void (*vkGetPhysicalDeviceProperties)(VkPhysicalDevice, VkPhysicalDeviceProperties *);
    void (*vkGetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDevice, uint32_t *, VkQueueFamilyProperties *);
    void (*vkGetPhysicalDeviceMemoryProperties)(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties *);
    VkResult (*vkCreateDevice)(VkPhysicalDevice, const VkDeviceCreateInfo *, const void *, VkDevice *);
    void (*vkDestroyDevice)(VkDevice, const void *);
    void (*vkGetDeviceQueue)(VkDevice, uint32_t, uint32_t, VkQueue *);
    VkResult (*vkCreateBuffer)(VkDevice, const VkBufferCreateInfo *, const void *, VkBuffer *);
    void (*vkDestroyBuffer)(VkDevice, VkBuffer, const void *);
    void (*vkGetBufferMemoryRequirements)(VkDevice, VkBuffer, VkMemoryRequirements *);
    VkResult (*vkAllocateMemory)(VkDevice, const VkMemoryAllocateInfo *, const void *, VkDeviceMemory *);
    void (*vkFreeMemory)(VkDevice, VkDeviceMemory, const void *);
    VkResult (*vkBindBufferMemory)(VkDevice, VkBuffer, VkDeviceMemory, VkDeviceSize);
    VkResult (*vkMapMemory)(VkDevice, VkDeviceMemory, VkDeviceSize, VkDeviceSize, VkFlags, void **);
    void (*vkUnmapMemory)(VkDevice, VkDeviceMemory);
    VkResult (*vkCreateShaderModule)(VkDevice, const VkShaderModuleCreateInfo *, const void *, VkShaderModule *);
    void (*vkDestroyShaderModule)(VkDevice, VkShaderModule, const void *);
    VkResult (*vkCreateDescriptorSetLayout)(VkDevice, const VkDescriptorSetLayoutCreateInfo *, const void *, VkDescriptorSetLayout *);
    void (*vkDestroyDescriptorSetLayout)(VkDevice, VkDescriptorSetLayout, const void *);
    VkResult (*vkCreatePipelineLayout)(VkDevice, const VkPipelineLayoutCreateInfo *, const void *, VkPipelineLayout *);
    void (*vkDestroyPipelineLayout)(VkDevice, VkPipelineLayout, const void *);
    VkResult (*vkCreateComputePipelines)(VkDevice, uint64_t, uint32_t, const VkComputePipelineCreateInfo *, const void *, VkPipeline *);
    void (*vkDestroyPipeline)(VkDevice, VkPipeline, const void *);
    VkResult (*vkCreateDescriptorPool)(VkDevice, const VkDescriptorPoolCreateInfo *, const void *, VkDescriptorPool *);
    void (*vkDestroyDescriptorPool)(VkDevice, VkDescriptorPool, const void *);
    VkResult (*vkAllocateDescriptorSets)(VkDevice, const VkDescriptorSetAllocateInfo *, VkDescriptorSet *);
    void (*vkUpdateDescriptorSets)(VkDevice, uint32_t, const VkWriteDescriptorSet *, uint32_t, const void *);
    VkResult (*vkCreateCommandPool)(VkDevice, const VkCommandPoolCreateInfo *, const void *, VkCommandPool *);
    void (*vkDestroyCommandPool)(VkDevice, VkCommandPool, const void *);
    VkResult (*vkAllocateCommandBuffers)(VkDevice, const VkCommandBufferAllocateInfo *, VkCommandBuffer *);
    void (*vkFreeCommandBuffers)(VkDevice, VkCommandPool, uint32_t, const VkCommandBuffer *);
    VkResult (*vkBeginCommandBuffer)(VkCommandBuffer, const VkCommandBufferBeginInfo *);
    VkResult (*vkEndCommandBuffer)(VkCommandBuffer);
    void (*vkCmdBindPipeline)(VkCommandBuffer, uint32_t, VkPipeline);
    void (*vkCmdBindDescriptorSets)(VkCommandBuffer, uint32_t, VkPipelineLayout, uint32_t, uint32_t, const VkDescriptorSet *, uint32_t, const uint32_t *);
    void (*vkCmdDispatch)(VkCommandBuffer, uint32_t, uint32_t, uint32_t);
    VkResult (*vkCreateFence)(VkDevice, const VkFenceCreateInfo *, const void *, VkFence *);
    void (*vkDestroyFence)(VkDevice, VkFence, const void *);
    VkResult (*vkQueueSubmit)(VkQueue, uint32_t, const VkSubmitInfo *, VkFence);
    VkResult (*vkWaitForFences)(VkDevice, uint32_t, const VkFence *, uint32_t, uint64_t);
} GpuVk;

static GpuVk g_vk;

#define LOAD_VK(fn) do { g_vk.fn = dlsym(g_vk.lib, #fn); if (!g_vk.fn) return false; } while (0)

static bool gpu_vk_init(void) {
    if (g_vk.initialized) return g_vk.available;
    g_vk.initialized = true;
    g_vk.available = false;
    snprintf(g_vk.device_name, sizeof(g_vk.device_name), "CPU-fallback");

    g_vk.lib = dlopen("libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!g_vk.lib) return false;

    LOAD_VK(vkCreateInstance);
    LOAD_VK(vkDestroyInstance);
    LOAD_VK(vkEnumeratePhysicalDevices);
    LOAD_VK(vkGetPhysicalDeviceProperties);
    LOAD_VK(vkGetPhysicalDeviceQueueFamilyProperties);
    LOAD_VK(vkGetPhysicalDeviceMemoryProperties);
    LOAD_VK(vkCreateDevice);
    LOAD_VK(vkDestroyDevice);
    LOAD_VK(vkGetDeviceQueue);
    LOAD_VK(vkCreateBuffer);
    LOAD_VK(vkDestroyBuffer);
    LOAD_VK(vkGetBufferMemoryRequirements);
    LOAD_VK(vkAllocateMemory);
    LOAD_VK(vkFreeMemory);
    LOAD_VK(vkBindBufferMemory);
    LOAD_VK(vkMapMemory);
    LOAD_VK(vkUnmapMemory);
    LOAD_VK(vkCreateShaderModule);
    LOAD_VK(vkDestroyShaderModule);
    LOAD_VK(vkCreateDescriptorSetLayout);
    LOAD_VK(vkDestroyDescriptorSetLayout);
    LOAD_VK(vkCreatePipelineLayout);
    LOAD_VK(vkDestroyPipelineLayout);
    LOAD_VK(vkCreateComputePipelines);
    LOAD_VK(vkDestroyPipeline);
    LOAD_VK(vkCreateDescriptorPool);
    LOAD_VK(vkDestroyDescriptorPool);
    LOAD_VK(vkAllocateDescriptorSets);
    LOAD_VK(vkUpdateDescriptorSets);
    LOAD_VK(vkCreateCommandPool);
    LOAD_VK(vkDestroyCommandPool);
    LOAD_VK(vkAllocateCommandBuffers);
    LOAD_VK(vkFreeCommandBuffers);
    LOAD_VK(vkBeginCommandBuffer);
    LOAD_VK(vkEndCommandBuffer);
    LOAD_VK(vkCmdBindPipeline);
    LOAD_VK(vkCmdBindDescriptorSets);
    LOAD_VK(vkCmdDispatch);
    LOAD_VK(vkCreateFence);
    LOAD_VK(vkDestroyFence);
    LOAD_VK(vkQueueSubmit);
    LOAD_VK(vkWaitForFences);

    VkApplicationInfo app = {
        .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
        .pApplicationName = "RamaGPU",
        .applicationVersion = 1,
        .pEngineName = "Rama",
        .engineVersion = 1,
        .apiVersion = VK_API_VERSION_1_1,
    };
    VkInstanceCreateInfo ici = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pApplicationInfo = &app,
    };
    if (g_vk.vkCreateInstance(&ici, NULL, &g_vk.instance) != VK_SUCCESS) return false;

    uint32_t dev_count = 0;
    g_vk.vkEnumeratePhysicalDevices(g_vk.instance, &dev_count, NULL);
    if (dev_count == 0) return false;
    if (dev_count > 16) dev_count = 16;
    VkPhysicalDevice devs[16];
    g_vk.vkEnumeratePhysicalDevices(g_vk.instance, &dev_count, devs);

    // Prefer discrete GPU (e.g. NVIDIA GeForce RTX 5080)
    VkPhysicalDevice chosen = devs[0];
    VkPhysicalDeviceProperties chosen_props;
    memset(&chosen_props, 0, sizeof(chosen_props));
    g_vk.vkGetPhysicalDeviceProperties(chosen, &chosen_props);
    for (uint32_t i = 0; i < dev_count; i++) {
        VkPhysicalDeviceProperties props;
        memset(&props, 0, sizeof(props));
        g_vk.vkGetPhysicalDeviceProperties(devs[i], &props);
        if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) {
            chosen = devs[i];
            chosen_props = props;
            break;
        }
    }
    g_vk.phys = chosen;
    snprintf(g_vk.device_name, sizeof(g_vk.device_name), "%s", chosen_props.deviceName);
    g_vk.vkGetPhysicalDeviceMemoryProperties(g_vk.phys, &g_vk.mem_props);

    uint32_t qf_count = 0;
    g_vk.vkGetPhysicalDeviceQueueFamilyProperties(g_vk.phys, &qf_count, NULL);
    if (qf_count == 0) return false;
    if (qf_count > 32) qf_count = 32;
    VkQueueFamilyProperties qfs[32];
    g_vk.vkGetPhysicalDeviceQueueFamilyProperties(g_vk.phys, &qf_count, qfs);
    bool found_q = false;
    for (uint32_t i = 0; i < qf_count; i++) {
        if (qfs[i].queueFlags & VK_QUEUE_COMPUTE_BIT) {
            g_vk.queue_family = i;
            found_q = true;
            break;
        }
    }
    if (!found_q) return false;

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = g_vk.queue_family,
        .queueCount = 1,
        .pQueuePriorities = &prio,
    };
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &qci,
    };
    if (g_vk.vkCreateDevice(g_vk.phys, &dci, NULL, &g_vk.device) != VK_SUCCESS) return false;
    g_vk.vkGetDeviceQueue(g_vk.device, g_vk.queue_family, 0, &g_vk.queue);

    VkCommandPoolCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .queueFamilyIndex = g_vk.queue_family,
    };
    if (g_vk.vkCreateCommandPool(g_vk.device, &cpci, NULL, &g_vk.cmd_pool) != VK_SUCCESS) return false;

    VkDescriptorSetLayoutBinding bindings[4];
    for (uint32_t i = 0; i < 4; i++) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
        bindings[i].pImmutableSamplers = NULL;
    }
    VkDescriptorSetLayoutCreateInfo dslci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 4,
        .pBindings = bindings,
    };
    if (g_vk.vkCreateDescriptorSetLayout(g_vk.device, &dslci, NULL, &g_vk.ds_layout) != VK_SUCCESS) return false;

    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1,
        .pSetLayouts = &g_vk.ds_layout,
    };
    if (g_vk.vkCreatePipelineLayout(g_vk.device, &plci, NULL, &g_vk.pipe_layout) != VK_SUCCESS) return false;

    g_vk.available = true;
    return true;
}

static int find_host_mem_type(uint32_t type_bits) {
    uint32_t want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    for (uint32_t i = 0; i < g_vk.mem_props.memoryTypeCount; i++) {
        if ((type_bits & (1U << i)) && (g_vk.mem_props.memoryTypes[i].propertyFlags & want) == want) {
            return (int)i;
        }
    }
    return -1;
}

static bool create_host_buf(VkDeviceSize sz, VkBuffer *out_b, VkDeviceMemory *out_m) {
    if (sz < 16) sz = 16;
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = sz,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
        .sharingMode = VK_SHARING_MODE_EXCLUSIVE,
    };
    if (g_vk.vkCreateBuffer(g_vk.device, &bci, NULL, out_b) != VK_SUCCESS) return false;
    VkMemoryRequirements req;
    g_vk.vkGetBufferMemoryRequirements(g_vk.device, *out_b, &req);
    int mtype = find_host_mem_type(req.memoryTypeBits);
    if (mtype < 0) return false;
    VkMemoryAllocateInfo mai = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = req.size,
        .memoryTypeIndex = (uint32_t)mtype,
    };
    if (g_vk.vkAllocateMemory(g_vk.device, &mai, NULL, out_m) != VK_SUCCESS) return false;
    return g_vk.vkBindBufferMemory(g_vk.device, *out_b, *out_m, 0) == VK_SUCCESS;
}

const char *rama_gpu_device_name(void) {
    gpu_vk_init();
    return g_vk.device_name;
}

bool rama_gpu_dispatch(const CodeNode *node, uint32_t n, const uint32_t *in0,
                       const uint32_t *in1, uint32_t *out, char *dev_name_buf, size_t dev_name_sz) {
    if (n == 0) return true;
    if (!gpu_vk_init()) {
        if (dev_name_buf && dev_name_sz > 0) snprintf(dev_name_buf, dev_name_sz, "CPU-fallback");
        rama_cpu_dispatch(node, n, in0, in1, out);
        return false;
    }
    if (dev_name_buf && dev_name_sz > 0) snprintf(dev_name_buf, dev_name_sz, "%s", g_vk.device_name);

    uint32_t word_count = 0;
    uint32_t *spv = spirv_compile_kernel(node, &word_count);
    VkShaderModuleCreateInfo smci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)word_count * sizeof(uint32_t),
        .pCode = spv,
    };
    VkShaderModule sm = 0;
    VkResult r = g_vk.vkCreateShaderModule(g_vk.device, &smci, NULL, &sm);
    free(spv);
    if (r != VK_SUCCESS) return false;

    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT,
            .module = sm,
            .pName = "main",
        },
        .layout = g_vk.pipe_layout,
    };
    VkPipeline pipe = 0;
    if (g_vk.vkCreateComputePipelines(g_vk.device, 0, 1, &cpci, NULL, &pipe) != VK_SUCCESS) {
        g_vk.vkDestroyShaderModule(g_vk.device, sm, NULL);
        return false;
    }

    VkDeviceSize bsz = (VkDeviceSize)n * sizeof(uint32_t);
    VkBuffer bufs[4] = {0};
    VkDeviceMemory mems[4] = {0};
    VkDeviceSize sizes[4] = { bsz, bsz, bsz, 16 };
    bool ok = true;
    for (int i = 0; i < 4; i++) {
        if (!create_host_buf(sizes[i], &bufs[i], &mems[i])) { ok = false; break; }
    }
    if (ok) {
        void *p = NULL;
        if (g_vk.vkMapMemory(g_vk.device, mems[0], 0, bsz, 0, &p) == VK_SUCCESS) {
            if (in0) memcpy(p, in0, bsz);
            else memset(p, 0, bsz);
            g_vk.vkUnmapMemory(g_vk.device, mems[0]);
        } else {
            ok = false;
        }
        if (ok && g_vk.vkMapMemory(g_vk.device, mems[1], 0, bsz, 0, &p) == VK_SUCCESS) {
            if (in1) memcpy(p, in1, bsz);
            else memset(p, 0, bsz);
            g_vk.vkUnmapMemory(g_vk.device, mems[1]);
        } else {
            ok = false;
        }
        if (ok && g_vk.vkMapMemory(g_vk.device, mems[3], 0, 16, 0, &p) == VK_SUCCESS) {
            uint32_t params[4] = { n, 0, 0, 0 };
            memcpy(p, params, 16);
            g_vk.vkUnmapMemory(g_vk.device, mems[3]);
        } else {
            ok = false;
        }

        VkDescriptorPoolSize psz = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 4 };
        VkDescriptorPoolCreateInfo dpci = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            .maxSets = 1,
            .poolSizeCount = 1,
            .pPoolSizes = &psz,
        };
        VkDescriptorPool dpool = 0;
        VkDescriptorSet dset = 0;
        if (g_vk.vkCreateDescriptorPool(g_vk.device, &dpci, NULL, &dpool) == VK_SUCCESS) {
            VkDescriptorSetAllocateInfo dsai = {
                .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
                .descriptorPool = dpool,
                .descriptorSetCount = 1,
                .pSetLayouts = &g_vk.ds_layout,
            };
            if (g_vk.vkAllocateDescriptorSets(g_vk.device, &dsai, &dset) == VK_SUCCESS) {
                VkDescriptorBufferInfo dbis[4];
                VkWriteDescriptorSet writes[4];
                for (int i = 0; i < 4; i++) {
                    dbis[i] = (VkDescriptorBufferInfo){ .buffer = bufs[i], .offset = 0, .range = sizes[i] };
                    writes[i] = (VkWriteDescriptorSet){
                        .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                        .dstSet = dset,
                        .dstBinding = (uint32_t)i,
                        .descriptorCount = 1,
                        .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                        .pBufferInfo = &dbis[i],
                    };
                }
                g_vk.vkUpdateDescriptorSets(g_vk.device, 4, writes, 0, NULL);

                VkCommandBufferAllocateInfo cbai = {
                    .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
                    .commandPool = g_vk.cmd_pool,
                    .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
                    .commandBufferCount = 1,
                };
                VkCommandBuffer cmd = NULL;
                if (g_vk.vkAllocateCommandBuffers(g_vk.device, &cbai, &cmd) == VK_SUCCESS) {
                    VkCommandBufferBeginInfo cbbi = {
                        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
                    };
                    if (g_vk.vkBeginCommandBuffer(cmd, &cbbi) != VK_SUCCESS) {
                        ok = false;
                    } else {
                        g_vk.vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
                        g_vk.vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.pipe_layout, 0, 1, &dset, 0, NULL);
                        uint32_t groups = (n + 63U) / 64U;
                        g_vk.vkCmdDispatch(cmd, groups, 1, 1);
                        if (g_vk.vkEndCommandBuffer(cmd) != VK_SUCCESS) ok = false;
                    }

                    VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
                    VkFence fence = 0;
                    if (ok && g_vk.vkCreateFence(g_vk.device, &fci, NULL, &fence) != VK_SUCCESS) ok = false;
                    if (ok) {
                        VkSubmitInfo si = {
                            .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
                            .commandBufferCount = 1,
                            .pCommandBuffers = &cmd,
                        };
                        if (g_vk.vkQueueSubmit(g_vk.queue, 1, &si, fence) != VK_SUCCESS) ok = false;
                        else if (g_vk.vkWaitForFences(g_vk.device, 1, &fence, 1, UINT64_MAX) != VK_SUCCESS) ok = false;
                    }
                    if (fence) g_vk.vkDestroyFence(g_vk.device, fence, NULL);
                    g_vk.vkFreeCommandBuffers(g_vk.device, g_vk.cmd_pool, 1, &cmd);

                    if (ok && out) {
                        if (g_vk.vkMapMemory(g_vk.device, mems[2], 0, bsz, 0, &p) == VK_SUCCESS) {
                            memcpy(out, p, bsz);
                            g_vk.vkUnmapMemory(g_vk.device, mems[2]);
                        } else {
                            ok = false;
                        }
                    }
                } else {
                    ok = false;
                }
            } else {
                ok = false;
            }
            g_vk.vkDestroyDescriptorPool(g_vk.device, dpool, NULL);
        } else {
            ok = false;
        }
    }

    for (int i = 0; i < 4; i++) {
        if (bufs[i]) g_vk.vkDestroyBuffer(g_vk.device, bufs[i], NULL);
        if (mems[i]) g_vk.vkFreeMemory(g_vk.device, mems[i], NULL);
    }
    g_vk.vkDestroyPipeline(g_vk.device, pipe, NULL);
    g_vk.vkDestroyShaderModule(g_vk.device, sm, NULL);
    return ok;
}

void rama_gpu_shutdown(void) {
    if (!g_vk.initialized) return;
    if (g_vk.available) {
        if (g_vk.pipe_layout) g_vk.vkDestroyPipelineLayout(g_vk.device, g_vk.pipe_layout, NULL);
        if (g_vk.ds_layout) g_vk.vkDestroyDescriptorSetLayout(g_vk.device, g_vk.ds_layout, NULL);
        if (g_vk.cmd_pool) g_vk.vkDestroyCommandPool(g_vk.device, g_vk.cmd_pool, NULL);
        if (g_vk.device) g_vk.vkDestroyDevice(g_vk.device, NULL);
        if (g_vk.instance) g_vk.vkDestroyInstance(g_vk.instance, NULL);
    }
    if (g_vk.lib) dlclose(g_vk.lib);
    memset(&g_vk, 0, sizeof(g_vk));
}
