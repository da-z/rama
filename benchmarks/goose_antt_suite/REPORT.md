# Rama verified scientific suite benchmark report

Generated 2027-01-01 08:51 UTC on AMD Ryzen 7 9800X3D 8-Core Processor (GPU: NVIDIA GeForce RTX 5080).

## Summary

- Verified packages: 51 of 51 (2905 zero-axiom proofs, 0 axioms, 0 holes, 1191/1191 mutants killed, 0 lint warnings).
- CPU workloads benchmarked: 54 (1T and 16T, `-O2`).
- Geometric mean 1T-to-MT scaling across CPU workloads: 9.33x.
- Geometric mean MT ratio: 0.12x vs Goose (47 matched), 0.41x vs C11 (47 matched).
- Blackwell `ptx-f32-sm120` GPU kernels: 5 run on NVIDIA GeForce RTX 5080, peak measured memory bandwidth 410.4 GB/s.

## CPU benchmark results (1T and 16T vs Goose and C11)

| Benchmark | Unit | Rama 1T | Rama MT | Scale | Goose 1T | Goose MT | C11 1T | C11 MT | Rama/Goose MT | Rama/C11 MT |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `astar_align` | K reads/s | 4.021 | 35.888 | 8.93x | 4.965 | 31.737 | 3.770 | 24.860 | 1.13x | 1.44x |
| `battery_spme` | G shell-steps/s | 1.579 | 11.956 | 7.57x | 19.500 | 225.720 | 17.090 | 143.350 | 0.05x | 0.08x |
| `cardiac_mono` | G vox-steps/s | 0.263 | 2.089 | 7.94x | 3.210 | 19.150 | 3.180 | 17.580 | 0.11x | 0.12x |
| `cheb_quantum` | G eff-site-stages/s | 0.459 | 6.071 | 13.23x | 10.581 | 54.464 | 2.643 | 12.161 | 0.11x | 0.50x |
| `chunks` | M ops/s | 223.121 | 1224.011 | 5.49x | — | — | — | — | — | — |
| `climate_gcm` | G eff-cell-stages/s | 0.379 | 2.731 | 7.21x | 2.323 | 9.056 | 1.331 | 6.187 | 0.30x | 0.44x |
| `cryo_bnb` | G eff-cmp/s | 182.638 | 1730.313 | 9.47x | 463.270 | 3717.939 | 44.870 | 347.170 | 0.47x | 4.98x |
| `cryo_em` | G cmp/s | 7.936 | 74.986 | 9.45x | 32.280 | 271.750 | 22.910 | 197.470 | 0.28x | 0.38x |
| `ct_recon` | G vox-proj/s | 0.124 | 1.051 | 8.48x | 1.080 | 9.460 | 1.090 | 7.860 | 0.11x | 0.13x |
| `ctdna_call` | M evals/s | 11.446 | 108.831 | 9.51x | 883.100 | 6255.000 | 896.400 | 6212.200 | 0.02x | 0.02x |
| `deepseek_v4_core` | GFLOP/s | 9.958 | 98.839 | 9.93x | — | — | — | — | — | — |
| `dna_align:sw64` | GCUPS | 1.486 | 12.607 | 8.48x | 137.100 | 1164.800 | 127.900 | 662.800 | 0.01x | 0.02x |
| `dna_align:myers64x8` | GCUPS | 37.516 | 311.304 | 8.30x | 274.000 | 2849.000 | 319.200 | 1776.200 | 0.11x | 0.18x |
| `edt_3d` | G vox/s | 0.045 | 0.373 | 8.29x | 0.087 | 0.877 | 0.020 | 0.201 | 0.43x | 1.86x |
| `epi_seir` | G reg-days/s | 0.431 | 3.723 | 8.64x | 2.910 | 42.430 | 2.790 | 40.750 | 0.09x | 0.09x |
| `flash_attn` | GFLOP/s | 9.573 | 92.452 | 9.66x | 58.570 | 515.280 | 46.690 | 441.020 | 0.18x | 0.21x |
| `fmm_nbody` | G eff-pairs/s | 0.998 | 12.791 | 12.82x | 18.124 | 115.752 | 0.470 | 3.320 | 0.11x | 3.85x |
| `fusion_pic` | G p-steps/s | 0.059 | 0.492 | 8.34x | 0.940 | 11.380 | 0.870 | 7.360 | 0.04x | 0.07x |
| `goose_torch` | GFLOP/s | 16.882 | 177.551 | 10.52x | — | — | — | — | — | — |
| `hodgkin_huxley` | M neuron-steps/s | 70.324 | 583.282 | 8.29x | 1829.100 | 13903.600 | 1710.900 | 11788.300 | 0.04x | 0.05x |
| `int4_gemv` | G eff-FLOP/s | 16.230 | 93.928 | 5.79x | 70.094 | 469.381 | 11.119 | 64.422 | 0.20x | 1.46x |
| `lowrank_evo` | G eff-FLOP/s | 213.811 | 2201.985 | 10.30x | 658.750 | 3482.290 | 27.305 | 204.834 | 0.63x | 10.75x |
| `mc_dose` | M photons/s | 3.276 | 42.094 | 12.85x | 17.800 | 224.100 | 10.500 | 98.200 | 0.19x | 0.43x |
| `mla_attn` | G eff-FLOP/s | 10.439 | 113.102 | 10.83x | 40.906 | 338.404 | 8.348 | 32.283 | 0.33x | 3.50x |
| `moe_fused` | GFLOP/s | 27.879 | 290.761 | 10.43x | 151.250 | 936.165 | 47.939 | 303.752 | 0.31x | 0.96x |
| `molecular_dynamics` | M atom-steps/s | 0.415 | 5.374 | 12.95x | 17.770 | 142.010 | 18.350 | 116.610 | 0.04x | 0.05x |
| `mri_cs` | M pix-iters/s | 13.031 | 127.922 | 9.82x | 51.500 | 367.900 | 35.600 | 284.700 | 0.35x | 0.45x |
| `multigrid_3d` | G eff-vox-steps/s | 9.788 | 57.463 | 5.87x | 24.895 | 129.776 | 4.196 | 26.050 | 0.44x | 2.21x |
| `nystrom_gp` | G eff-FLOP/s | 891.250 | 6574.665 | 7.38x | 7831.868 | 28170.483 | 4.483 | 26.989 | 0.23x | 243.61x |
| `pair_hmm` | GCUPS | 0.202 | 1.703 | 8.43x | 17.800 | 122.300 | 18.700 | 119.000 | 0.01x | 0.01x |
| `phylo_like` | G node-sites/s | 0.264 | 2.164 | 8.20x | 2.280 | 18.670 | 2.060 | 14.030 | 0.12x | 0.15x |
| `pme_electrostatics` | G pairs/s | 0.034 | 0.410 | 12.06x | 2.730 | 18.980 | 2.460 | 16.330 | 0.02x | 0.03x |
| `ppr_push` | G eff-edges/s | 352.559 | 4290.032 | 12.17x | 881.576 | 8925.180 | 43.675 | 307.490 | 0.48x | 13.95x |
| `pq_ann` | G eff-FLOP/s | 602.237 | 8732.008 | 14.50x | 7268.433 | 62258.274 | 8.348 | 61.695 | 0.14x | 141.54x |
| `protein_evo` | G tri-mac/s | 4.491 | 57.450 | 12.79x | 34.260 | 259.270 | 31.460 | 155.640 | 0.22x | 0.37x |
| `quantum_chem:boys` | M pts/s | 22.870 | 333.787 | 14.59x | 2410.300 | 19175.400 | 2530.700 | 16086.900 | 0.02x | 0.02x |
| `quantum_chem:pbe` | M pts/s | 9.889 | 111.466 | 11.27x | 671.500 | 7826.000 | 713.200 | 5722.100 | 0.01x | 0.02x |
| `rad_transfer` | G layer-cols/s | 0.133 | 1.052 | 7.91x | 1.770 | 16.800 | 2.180 | 15.900 | 0.06x | 0.07x |
| `ray_tracer` | M rays/s | 3.201 | 27.638 | 8.63x | — | — | — | — | — | — |
| `ray_tracer_pure` | M rays/s | 5.512 | 57.489 | 10.43x | — | — | — | — | — | — |
| `rkl2_sts` | G eff-vox-steps/s | 14.704 | 110.770 | 7.53x | 19.723 | 112.107 | 6.140 | 32.610 | 0.99x | 3.40x |
| `rounding` | M ops/s | 128.755 | 884.227 | 6.87x | — | — | — | — | — | — |
| `seismic_fdtd` | G cell-steps/s | 0.508 | 3.389 | 6.67x | 0.700 | 4.230 | 0.670 | 2.650 | 0.80x | 1.28x |
| `sinkhorn_ot` | G eff-FLOP/s | 64.207 | 874.995 | 13.63x | 816.319 | 5163.741 | 5.302 | 72.263 | 0.17x | 12.11x |
| `sparse_flash` | G eff-FLOP/s | 252.639 | 1896.212 | 7.51x | 853.550 | 5234.653 | 38.480 | 259.020 | 0.36x | 7.32x |
| `ssm_hyena` | G eff-FLOP/s | 113.131 | 1366.105 | 12.08x | 2658.265 | 14560.299 | 88.009 | 632.141 | 0.09x | 2.16x |
| `tsunami_swe` | G cell-steps/s | 0.033 | 0.236 | 7.15x | 0.570 | 4.300 | 0.620 | 4.080 | 0.05x | 0.06x |
| `tumor_pde` | G vox-steps/s | 0.074 | 0.824 | 11.14x | 1.200 | 9.640 | 1.610 | 7.330 | 0.09x | 0.11x |
| `var_poisson_cg` | G eff-nnz/s | 0.140 | 1.927 | 13.76x | 8.111 | 32.888 | 2.459 | 16.608 | 0.06x | 0.12x |
| `vina_dock` | G pairs/s | 0.028 | 0.371 | 13.25x | 1.520 | 13.090 | 1.340 | 9.850 | 0.03x | 0.04x |
| `wfa_align:wfa2` | K reads/s | 132.191 | 1261.815 | 9.55x | 652.000 | 5074.800 | 576.300 | 4057.700 | 0.25x | 0.31x |
| `wfa_align:chain` | M anchors/s | 10.345 | 83.779 | 8.10x | 108.100 | 1044.400 | 107.900 | 1003.400 | 0.08x | 0.08x |
| `wildfire_spread` | G cell-steps/s | 0.222 | 1.271 | 5.73x | 1.330 | 7.940 | 1.290 | 6.310 | 0.16x | 0.20x |
| `zlib` | MB/s | 155.060 | 1370.545 | 8.84x | — | — | — | — | — | — |

## Blackwell `ptx-f32-sm120` GPU results (NVIDIA GeForce RTX 5080, 16.78M elements)

| Kernel | Workload | Latency (ms) | Bandwidth (GB/s) | Throughput | ptxas (regs/spills) | vs Goose MT | Checksum |
|---|---|---:|---:|---:|---|---:|---:|
| `hh_f32` | 16-step Rush-Larsen HH | 6.174 | 32.6 | 43.52 G neuron-steps/s | 26 regs, 0B spill | 3.1x | `1511285504` |
| `boys_f32` | Boys F_0..F_4 Pade + 8-step rec | 0.493 | 408.0 | 34.00 G pts/s | 17 regs, 0B spill | 1.8x | `720122112` |
| `pme_f32` | Ewald erfc/r + LJ r^-12-r^-6 | 0.491 | 410.4 | 34.20 G pairs/s | 19 regs, 0B spill | 1.8x | `3623095040` |
| `sinkhorn_f32` | 8-step log-stabilized Sinkhorn | 0.589 | 341.9 | 227.92 G coupling-steps/s | 22 regs, 0B spill | — | `957238016` |
| `rkl2_f32` | 16-stage RKL2 diffusion | 0.494 | 407.2 | 542.88 G eff-vox-steps/s | 17 regs, 0B spill | 4.8x | `27253760` |

## Verification details

| Package | Status | Zero-axiom proofs | Spec fuzz mutants |
|---|---|---:|---:|
| `astar_align` | PASS | 27 | 13/13 |
| `battery_spme` | PASS | 59 | 23/23 |
| `cardiac_mono` | PASS | 58 | 25/25 |
| `cheb_quantum` | PASS | 61 | 22/22 |
| `chunks` | PASS | 39 | 11/11 |
| `climate_gcm` | PASS | 50 | 20/20 |
| `cryo_bnb` | PASS | 50 | 16/16 |
| `cryo_em` | PASS | 47 | 20/20 |
| `ct_recon` | PASS | 59 | 36/36 |
| `ctdna_call` | PASS | 45 | 9/9 |
| `deepseek_v4_core` | PASS | 69 | 30/30 |
| `dna_align` | PASS | 47 | 18/18 |
| `edt_3d` | PASS | 60 | 31/31 |
| `epi_seir` | PASS | 68 | 37/37 |
| `flash_attn` | PASS | 64 | 33/33 |
| `fmm_nbody` | PASS | 68 | 25/25 |
| `fusion_pic` | PASS | 61 | 16/16 |
| `goose_torch` | PASS | 71 | 36/36 |
| `hodgkin_huxley` | PASS | 55 | 12/12 |
| `int4_gemv` | PASS | 60 | 25/25 |
| `lowrank_evo` | PASS | 57 | 30/30 |
| `mc_dose` | PASS | 55 | 14/14 |
| `mla_attn` | PASS | 50 | 24/24 |
| `moe_fused` | PASS | 55 | 28/28 |
| `molecular_dynamics` | PASS | 60 | 25/25 |
| `mri_cs` | PASS | 72 | 41/41 |
| `multigrid_3d` | PASS | 68 | 29/29 |
| `nystrom_gp` | PASS | 57 | 27/27 |
| `pair_hmm` | PASS | 49 | 11/11 |
| `phylo_like` | PASS | 50 | 11/11 |
| `pme_electrostatics` | PASS | 44 | 10/10 |
| `ppr_push` | PASS | 56 | 24/24 |
| `pq_ann` | PASS | 55 | 18/18 |
| `protein_evo` | PASS | 52 | 23/23 |
| `quantum_chem` | PASS | 49 | 11/11 |
| `rad_transfer` | PASS | 66 | 26/26 |
| `ray_tracer` | PASS | 59 | 21/21 |
| `ray_tracer_pure` | PASS | 64 | 21/21 |
| `rkl2_sts` | PASS | 70 | 32/32 |
| `rounding` | PASS | 58 | 5/5 |
| `seismic_fdtd` | PASS | 60 | 26/26 |
| `sinkhorn_ot` | PASS | 58 | 28/28 |
| `sparse_flash` | PASS | 66 | 36/36 |
| `ssm_hyena` | PASS | 67 | 29/29 |
| `tsunami_swe` | PASS | 65 | 31/31 |
| `tumor_pde` | PASS | 56 | 21/21 |
| `var_poisson_cg` | PASS | 73 | 38/38 |
| `vina_dock` | PASS | 50 | 18/18 |
| `wfa_align` | PASS | 32 | 20/20 |
| `wildfire_spread` | PASS | 58 | 22/22 |
| `zlib` | PASS | 56 | 33/33 |
