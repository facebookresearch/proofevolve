# Third-Party Notices

The proof bodies in `proofs/` and all code in this repository are released under the CC BY-NC 4.0 license
(see `LICENSE`). Each file in `proofs/` also contains a theorem statement taken unchanged from a public
benchmark. Those statements remain under their original licenses, listed below.

## IMO-LeanProofBench

Files: `proofs/imo_leanproofbench/*.lean` (the statement and the comment above it in each file).

Source: `imobench/lean_proof_bench.csv` in https://github.com/google-deepmind/superhuman
(see also https://imobench.github.io). Copyright 2025 Google LLC. The benchmark materials are licensed
under the Creative Commons Attribution 4.0 International License (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/legalcode. The statements are used without modification,
except that the line `import ProofLib` is added after `import Mathlib` and a copyright comment is
added at the top of each file. The licensor provides the
materials "as is", without warranties of any kind, as stated in Section 5 of the license. The superhuman
repository licenses its code under the Apache License 2.0 and its other materials under CC BY 4.0.

Please cite:

```bibtex
@inproceedings{luong-etal-2025-towards,
    title = "Towards Robust Mathematical Reasoning",
    author  = {Thang Luong and Dawsen Hwang and Hoang H. Nguyen and Golnaz Ghiasi and Yuri Chervonyi and Insuk Seo and Junsu Kim and Garrett Bingham and Jonathan Lee and Swaroop Mishra and Alex Zhai and Clara Huiyi Hu and Henryk Michalewski and Jimin Kim and Jeonghyun Ahn and Junhwi Bae and Xingyou Song and Trieu H. Trinh and Quoc V. Le and Junehyuk Jung},
    booktitle = "Proceedings of the 2025 Conference on Empirical Methods in Natural Language Processing",
    year = "2025",
    url = "https://aclanthology.org/2025.emnlp-main.1794/",
}
```

## CombiBench

Files: `proofs/combibench/*.lean` (everything between the copyright comment and the proof of the main
theorem in each file).

Source: `lean/CombiBench/with_solution/*_sol.lean` in https://github.com/MoonshotAI/CombiBench. The
statements are used without modification; only a copyright comment is added at the top of each file.
The CombiBench license notice follows.

```
The MIT License (MIT)

Copyright (c) 2025 Moonshot AI and Project Numina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
```

Please cite:

```bibtex
@misc{liu2025combibench,
  title={CombiBench: Benchmarking LLM Capability for Combinatorial Mathematics},
  author={Junqi Liu and Xiaohan Lin and Jonas Bayer and Yael Dillies and Weijie Jiang and Xiaodan Liang and Roman Soletskyi and Haiming Wang and Yunzhou Xie and Beibei Xiong and Zhengfeng Yang and Jujian Zhang and Lihong Zhi and Jia Li and Zhengying Liu},
  year={2025},
  eprint={2505.03171},
  archivePrefix={arXiv},
  primaryClass={cs.AI},
  url={https://arxiv.org/abs/2505.03171},
}
```

## PutnamBench

`proofs/putnambench/solved.txt` lists problem names only. No PutnamBench statements or proofs are
included. PutnamBench: https://github.com/trishullab/PutnamBench.

## External dependencies

Lean 4 (https://github.com/leanprover/lean4, Apache License 2.0) and Mathlib
(https://github.com/leanprover-community/mathlib4, Apache License 2.0) are external dependencies. They
are not included in this repository; `env/*/lakefile.lean` and `env/*/lake-manifest.json` only pin the
versions that Lake downloads. The Python clients `openai` and `anthropic` are installed from PyPI under
their own licenses.
