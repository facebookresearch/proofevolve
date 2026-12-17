<h1 align="center">ProofEvolve: Neuro-Symbolic Evolution for Formal Automated Theorem Proving</h1>

<p align="center">
  <a href="https://arxiv.org/abs/2608.26334"><img src="https://img.shields.io/badge/arXiv-2608.26334-b31b1b.svg" alt="arXiv"></a>
  <a href="https://facebookresearch.github.io/proofevolve/"><img src="https://img.shields.io/badge/Project-Page-1f6feb.svg" alt="Project Page"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-CC%20BY--NC%204.0-lightgrey.svg" alt="License: CC BY-NC 4.0"></a>
  <a href="requirements.txt"><img src="https://img.shields.io/badge/Python-3.10%2B-3776ab.svg" alt="Python 3.10+"></a>
  <a href="env"><img src="https://img.shields.io/badge/Lean-4-5c2d91.svg" alt="Lean 4"></a>
</p>

<p align="center">
  <a href="https://wenqian-ye.github.io/">Wenqian Ye</a><sup>1,2,*</sup>,
  <a href="https://guanziwei.github.io/">Ziwei Guan</a><sup>2,*</sup>,
  <a href="https://scholar.google.com/citations?user=kqUWFoAAAAAJ">Eric Xie</a><sup>1</sup>,
  <a href="https://bohanliu.com/">Bohan Liu</a><sup>1</sup>,
  <a href="https://scholar.google.com/citations?user=7W2HsqsAAAAJ">Shivani Modi</a><sup>2</sup>,
  <a href="https://scholar.google.com/citations?user=O980xUoAAAAJ">Buyun Zhang</a><sup>2</sup>,
  <a href="https://scholar.google.com/citations?user=Wa04AJoAAAAJ">Ellie Dingqiao Wen</a><sup>2</sup>,
  <a href="https://www.cs.virginia.edu/~rmw7my/index.html">Henry Kautz</a><sup>1</sup>,
  <a href="https://www.cs.virginia.edu/~az9eg/website/home.html">Aidong Zhang</a><sup>1</sup>
  <br>
  <sup>1</sup>University of Virginia &nbsp;&nbsp; <sup>2</sup>Meta AI
  <br>
  <sup>*</sup>Core contributors
</p>

Code and verified Lean 4 proofs for **ProofEvolve** (AAAI 2027), an evolutionary prover in which a language model proposes proof steps and the Lean kernel checks every step.

## Overview

ProofEvolve is a neuro-symbolic evolutionary framework that evolves explicit, formally verified symbolic proof structures with neural models. The neural model proposes variation operators, including decompositions, repairs and schema recombinations, and the symbolic Lean kernel verifies every proof transition. Within each problem, ProofEvolve evolves partial AND-OR proof DAGs in a behaviorally indexed archive and ranks them by verified closure, a graded fitness computed from kernel-accepted subgoals. Across problems, kernel-checked schema extraction adds newly proved results to a persistent library that later proofs can reuse.

## Repository Structure

```
proofevolve/                 Python package
  engine/                    the evolutionary search
    proofdag.py              AND-OR proof DAG and its closed goals
    closure.py               verified closure rho and the counterfactual gain used to pick the next goal
    descriptor.py            behavior descriptor of a proof DAG
    archive.py               MAP-Elites archive (several proof routes per target)
    schema.py                schema library: extraction with extract_goal, kernel check, retrieval
    lean_backend.py          renders a proof DAG as one Lean proof and checks it
    proposer.py              LLM policy for decompose / recombine / repair edges
    evolve.py                the search loop and its feature switches
    trace.py                 per-iteration JSONL traces
  run_evolve.py              CLI: run the search on a benchmark
  verify.py                  CLI: check one proof body against a benchmark statement
  lean.py                    Lean interface: compile, axiom audit, source assembly
  datasets.py                loaders for PutnamBench, IMO-LeanProofBench and CombiBench
  library.py                 loads the ProofLib catalog for the prompt
  api_models.py              OpenAI / Anthropic / Gemini clients behind one chat interface
  budget.py                  per-provider USD spend cap
  config.py                  paths and settings from environment variables
prooflib/
  ProofLib.lean              static schema library (158 general lemmas in 10 namespaces)
  library_catalog.txt        lemma names and signatures shown to the model
proofs/
  imo_leanproofbench/        32 complete Lean files (statement + proof)
  combibench/                49 complete Lean files (statement + proof)
  putnambench/solved.txt     232 problem names (no proofs, see below)
  putnambench/targets.txt    the 326 PutnamBench problems that need a proof and no answer
env/
  lean-v4.27/                Lake project: Lean v4.27.0 + Mathlib (PutnamBench, IMO-LeanProofBench)
  lean-v4.24/                Lake project: Lean v4.24.0 + Mathlib (CombiBench)
scripts/
  verify_all.py              compiles and axiom-audits every file in proofs/
  selftest.py                checks the search against Lean with a scripted policy (no model calls)
```

## Installation

**Python.** Python 3.10 or newer. The verifier uses only the standard library; the LLM clients are needed only to run the search.

```bash
git clone https://github.com/facebookresearch/proofevolve.git
cd proofevolve
pip install -r requirements.txt
```

**Lean.** Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. Each environment pins its own toolchain in `lean-toolchain`, and elan downloads it on first use.

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

**Lean environments.** The two Lake projects pin Lean and Mathlib exactly:

| Environment | Lean | Mathlib commit | Used for |
|---|---|---|---|
| `env/lean-v4.27` | v4.27.0 | `a3a10db0e9d66acbebf76c5e6a135066525ac900` | PutnamBench, IMO-LeanProofBench |
| `env/lean-v4.24` | v4.24.0 | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` | CombiBench |

Fetch the prebuilt Mathlib caches and build ProofLib in the v4.27 environment:

```bash
cp prooflib/ProofLib.lean env/lean-v4.27/
(cd env/lean-v4.27 && lake exe cache get && lake build ProofLib)
(cd env/lean-v4.24 && lake exe cache get)
```

## Verified Proofs

`proofs/` contains the proofs behind the ProofEvolve (Claude Opus 4.8) results in Table 1 of the paper.

| Benchmark | Included | Environment |
|---|---|---|
| IMO-LeanProofBench | 32 files in `proofs/imo_leanproofbench/` | `env/lean-v4.27` |
| CombiBench | 49 files in `proofs/combibench/` | `env/lean-v4.24` |
| PutnamBench | 232 names in `proofs/putnambench/solved.txt` | `env/lean-v4.27` |

Each IMO-LeanProofBench and CombiBench file is a complete Lean source: the official benchmark statement followed by the proof. The statements are unchanged, except that IMO-LeanProofBench files add the line `import ProofLib` after `import Mathlib`, so the v4.27 environment needs ProofLib built. PutnamBench asks that proofs of its problems not be posted publicly, so this repository lists only the names of the solved problems. The proofs are available to the PutnamBench maintainers on request.

To check all included proofs with one command:

```bash
python scripts/verify_all.py
```

For each file the script rejects `sorry`, `admit` and `native_decide`, compiles the file with `lake env lean` in the matching environment, and runs `#print axioms` on the main theorem, which may depend only on `propext`, `Classical.choice` and `Quot.sound`. It prints one `VERIFIED` or `FAILED` line per problem, then a summary per benchmark. Use `--benchmark combibench` or `--benchmark imo_leanproofbench` to check one benchmark, `--jobs N` to compile files in parallel, and `--timeout S` to change the per-file limit (default 900 s).

## Usage

**Verify a single proof.** Pass one or more files to the verifier:

```bash
python scripts/verify_all.py proofs/imo_leanproofbench/PB-Basic-001.lean
```

To check a new proof body (the tactics after `:= by`, starting at column 0) against a benchmark statement, set the environment variables from the next paragraph and use `proofevolve.verify`:

```bash
python -m proofevolve.verify --benchmark imo PB-Basic-001 my_body.lean
```

**Run the search on a benchmark.** Clone the benchmark sources ([PutnamBench](https://github.com/trishullab/PutnamBench), [IMO-LeanProofBench](https://github.com/google-deepmind/superhuman), [CombiBench](https://github.com/MoonshotAI/CombiBench)), point the environment variables at them, and provide an API key for one provider (`OPENAI_API_KEY`, `ANTHROPIC_API_KEY` or `GEMINI_API_KEY`, in the environment or in `.env`, see `.env.example`):

```bash
export PROOFEVOLVE_LEAN_PROJECT=$PWD/env/lean-v4.27
export PROOFEVOLVE_COMBI_PROJECT=$PWD/env/lean-v4.24
export PUTNAMBENCH_SRC=/path/to/PutnamBench/lean4/src
export IMO_BENCH_CSV=/path/to/superhuman/imobench/lean_proof_bench.csv
export COMBIBENCH_SOL=/path/to/CombiBench/lean/CombiBench/with_solution
export ANTHROPIC_API_KEY=...

python -m proofevolve.run_evolve --benchmark imo \
    --provider anthropic --model claude-opus-4-8 \
    --names PB-Basic-001,PB-Basic-002 \
    --max-iters 60 --cap-usd 20 --trace-dir traces_imo --out imo.json
```

Select targets with `--names a,b`, `--names-file` (one name per line, or a JSON list) or `--all`, which runs the target sets of the paper: the 326 PutnamBench problems in `proofs/putnambench/targets.txt`, the 60 IMO-LeanProofBench problems and the 100 CombiBench problems. The output JSON records, per problem, the final verified closure, iterations, tokens and cost, and for each solved problem the proof, the complete Lean source (with any schemas it applies) and its axioms. `--trace-dir` writes one JSONL file per problem with one record per iteration, and `--interactions-dir` also logs the user prompt and the reply of every model call. `--cap-usd` limits the spend per provider, estimated from the token counts the API reports and kept in `.api_spend.json`. `--workers N` runs N targets in parallel; with the default `--workers 1`, the schema library grows in target order. `--seed` sets the random seed.

Run outputs on PutnamBench contain proofs. PutnamBench asks that proofs of its problems not be posted publicly, so keep these files private.

**Self-test.** `python scripts/selftest.py --project env/lean-v4.27` runs the search with a scripted policy on two toy theorems, without model calls or API keys. It checks a decomposition, a repair, the extraction of a schema and its reuse on the second theorem.

**Feature switches.** `--ablation` turns off one mechanism of the search:

| `--ablation` | Effect |
|---|---|
| `full` (default) | all mechanisms on |
| `no_closure` | binary solved/unsolved fitness and random choice of the open node, instead of verified closure and gain scheduling |
| `no_archive` | a single global elite instead of the MAP-Elites archive |
| `no_schema` | no schema extraction or recombination |
| `no_decomposition` | no decompose operator (close attempts only) |
| `no_recombination` | no recombine operator |
| `no_repair` | no repair operator |

## Citation

```bibtex
@inproceedings{ye2027proofevolve,
  title     = {ProofEvolve: Neuro-Symbolic Evolution for Formal Automated Theorem Proving},
  author    = {Ye, Wenqian and Guan, Ziwei and Xie, Eric and Liu, Bohan and Modi, Shivani and Zhang, Buyun and Wen, Ellie Dingqiao and Kautz, Henry and Zhang, Aidong},
  booktitle = {Proceedings of the AAAI Conference on Artificial Intelligence},
  year      = {2027}
}
```

## License

The code and proofs are released under the CC BY-NC 4.0 license (see `LICENSE`). The benchmark statements in `proofs/` keep their original licenses (IMO-LeanProofBench: CC BY 4.0; CombiBench: MIT); see `THIRD_PARTY_NOTICES.md`.
