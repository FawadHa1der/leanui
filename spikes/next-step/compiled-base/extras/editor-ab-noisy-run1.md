| operation | base MP/s | fix MP/s | fix/base |
|---|--:|--:|--:|
| adjust: table (brightness, contrast, curve) @1MP | 679.5 | 678.7 | 1.00 |
| adjust: table (brightness, contrast, curve) @12MP | 666.2 | 677.0 | 1.02 |
| adjust: table + colour matrix @1MP | 177.5 | 183.3 | 1.03 |
| adjust: table + colour matrix @12MP | 184.8 | 174.1 | 0.94 |
| histogram @1MP | 187.1 | 112.5 | 0.60 |
| histogram @12MP | 189.5 | 176.6 | 0.93 |
| blur radius 2 @1MP | 37.3 | 27.5 | 0.74 |
| blur radius 2 @12MP | 33.2 | 36.2 | 1.09 |
| blur radius 8 @1MP | 13.8 | 12.0 | 0.87 |
| blur radius 8 @12MP | 14.7 | 14.4 | 0.98 |
| sharpen (amount 1, radius 2) @1MP | 20.8 | 19.5 | 0.94 |
| sharpen (amount 1, radius 2) @12MP | 20.3 | 19.2 | 0.95 |
| convolve 3×3 (emboss) @1MP | 48.2 | 31.8 | 0.66 |
| convolve 3×3 (emboss) @12MP | 46.4 | 46.3 | 1.00 |
| edge detect (Sobel) @1MP | 85.7 | 52.6 | 0.61 |
| edge detect (Sobel) @12MP | 72.8 | 78.7 | 1.08 |
| rotate 90° clockwise @1MP | 202.4 | 184.9 | 0.91 |
| rotate 90° clockwise @12MP | 512.5 | 512.4 | 1.00 |
| rotate 180° @1MP | 913.5 | 893.3 | 0.98 |
| rotate 180° @12MP | 694.5 | 686.7 | 0.99 |
| flip horizontal @1MP | 835.2 | 541.2 | 0.65 |
| flip horizontal @12MP | 723.7 | 642.5 | 0.89 |
| flip vertical @1MP | 3532.9 | 3422.5 | 0.97 |
| flip vertical @12MP | 2240.4 | 1925.0 | 0.86 |
| crop (centre half) @1MP | 7020.4 | 5398.5 | 0.77 |
| crop (centre half) @12MP | 7525.9 | 6039.3 | 0.80 |
| resize bilinear to 50 % @1MP | 350.1 | 197.8 | 0.56 |
| resize bilinear to 50 % @12MP | 343.9 | 321.8 | 0.94 |
| resize bilinear to 150 % @1MP | 36.4 | 33.7 | 0.93 |
| resize bilinear to 150 % @12MP | 35.2 | 29.3 | 0.83 |
| box downscale to 1/8 (preview) @1MP | 375.2 | 385.1 | 1.03 |
| box downscale to 1/8 (preview) @12MP | 396.2 | 285.0 | 0.72 |
| composite normal 60 % @1MP | 126.9 | 116.3 | 0.92 |
| composite normal 60 % @12MP | 106.2 | 91.4 | 0.86 |
| composite overlay 60 % @1MP | 69.4 | 65.7 | 0.95 |
| composite overlay 60 % @12MP | 52.4 | 65.3 | 1.25 |
| checksum (FNV-1a) @1MP | 174.7 | 175.2 | 1.00 |
| checksum (FNV-1a) @12MP | 167.7 | 169.7 | 1.01 |
| PNG encode, stored (level 0) @1MP | 115.9 | 117.9 | 1.02 |
| PNG encode, stored (level 0) @12MP | 105.1 | 105.1 | 1.00 |
| PNG encode, level 1 @1MP | 9.4 | 8.0 | 0.85 |
| PNG encode, level 1 @12MP | 9.1 | 8.6 | 0.95 |
| PNG encode, level 6 @1MP | 5.2 | 5.2 | 1.00 |
| PNG encode, level 6 @12MP | 4.9 | 5.0 | 1.02 |
| 200 dabs, radius 24 (MPix/s of the image) @1MP | 108.0 | 112.1 | 1.04 |
| 200 dabs, radius 24 (MPix/s of the image) @12MP | 919.8 | 884.5 | 0.96 |
| PNG decode (level 1 file) @1MP | 23.3 | 23.9 | 1.03 |
| PNG decode (level 1 file) @12MP | 21.4 | 23.5 | 1.10 |
| PNG decode (stored file) @1MP | 114.6 | 110.8 | 0.97 |
| PNG decode (stored file) @12MP | 89.0 | 96.1 | 1.08 |
geomean fix/base throughput 0.913 (min 0.56, max 1.25), rounds 3
