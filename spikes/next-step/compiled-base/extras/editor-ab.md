| operation | base MP/s | fix MP/s | fix/base |
|---|--:|--:|--:|
| adjust: table (brightness, contrast, curve) @1MP | 667.2 | 697.3 | 1.05 |
| adjust: table (brightness, contrast, curve) @12MP | 674.4 | 654.5 | 0.97 |
| adjust: table + colour matrix @1MP | 194.2 | 188.7 | 0.97 |
| adjust: table + colour matrix @12MP | 185.6 | 166.5 | 0.90 |
| histogram @1MP | 211.2 | 195.1 | 0.92 |
| histogram @12MP | 187.9 | 165.7 | 0.88 |
| blur radius 2 @1MP | 39.5 | 37.0 | 0.94 |
| blur radius 2 @12MP | 36.0 | 35.7 | 0.99 |
| blur radius 8 @1MP | 15.6 | 13.6 | 0.87 |
| blur radius 8 @12MP | 14.0 | 14.2 | 1.01 |
| sharpen (amount 1, radius 2) @1MP | 21.1 | 19.5 | 0.92 |
| sharpen (amount 1, radius 2) @12MP | 19.9 | 18.9 | 0.95 |
| convolve 3×3 (emboss) @1MP | 47.0 | 45.0 | 0.96 |
| convolve 3×3 (emboss) @12MP | 46.3 | 47.4 | 1.02 |
| edge detect (Sobel) @1MP | 79.7 | 79.0 | 0.99 |
| edge detect (Sobel) @12MP | 76.2 | 62.6 | 0.82 |
| rotate 90° clockwise @1MP | 192.4 | 200.8 | 1.04 |
| rotate 90° clockwise @12MP | 490.9 | 498.7 | 1.02 |
| rotate 180° @1MP | 808.5 | 902.0 | 1.12 |
| rotate 180° @12MP | 631.2 | 671.0 | 1.06 |
| flip horizontal @1MP | 898.5 | 873.9 | 0.97 |
| flip horizontal @12MP | 652.5 | 662.5 | 1.02 |
| flip vertical @1MP | 3585.1 | 3539.3 | 0.99 |
| flip vertical @12MP | 1742.7 | 1818.3 | 1.04 |
| crop (centre half) @1MP | 5784.2 | 5574.3 | 0.96 |
| crop (centre half) @12MP | 7103.2 | 6387.1 | 0.90 |
| resize bilinear to 50 % @1MP | 353.1 | 341.2 | 0.97 |
| resize bilinear to 50 % @12MP | 337.2 | 322.6 | 0.96 |
| resize bilinear to 150 % @1MP | 36.8 | 34.6 | 0.94 |
| resize bilinear to 150 % @12MP | 35.4 | 33.0 | 0.93 |
| box downscale to 1/8 (preview) @1MP | 375.3 | 386.4 | 1.03 |
| box downscale to 1/8 (preview) @12MP | 390.0 | 400.9 | 1.03 |
| composite normal 60 % @1MP | 123.4 | 122.6 | 0.99 |
| composite normal 60 % @12MP | 109.7 | 101.0 | 0.92 |
| composite overlay 60 % @1MP | 69.9 | 68.6 | 0.98 |
| composite overlay 60 % @12MP | 65.7 | 66.1 | 1.01 |
| checksum (FNV-1a) @1MP | 175.4 | 174.2 | 0.99 |
| checksum (FNV-1a) @12MP | 170.2 | 172.1 | 1.01 |
| PNG encode, stored (level 0) @1MP | 115.5 | 117.4 | 1.02 |
| PNG encode, stored (level 0) @12MP | 102.8 | 99.9 | 0.97 |
| PNG encode, level 1 @1MP | 9.0 | 9.2 | 1.02 |
| PNG encode, level 1 @12MP | 8.4 | 8.6 | 1.02 |
| PNG encode, level 6 @1MP | 5.2 | 4.6 | 0.88 |
| PNG encode, level 6 @12MP | 4.9 | 4.9 | 1.00 |
| 200 dabs, radius 24 (MPix/s of the image) @1MP | 106.0 | 112.8 | 1.06 |
| 200 dabs, radius 24 (MPix/s of the image) @12MP | 1088.5 | 886.9 | 0.81 |
| PNG decode (level 1 file) @1MP | 23.8 | 23.6 | 0.99 |
| PNG decode (level 1 file) @12MP | 23.3 | 23.6 | 1.01 |
| PNG decode (stored file) @1MP | 108.7 | 112.3 | 1.03 |
| PNG decode (stored file) @12MP | 93.9 | 101.2 | 1.08 |
geomean fix/base throughput 0.977 (min 0.81, max 1.12), rounds 3
