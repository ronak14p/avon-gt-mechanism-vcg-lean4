# The price of a trade guarantee

Anonymous manuscript, 12 pages. The main results concern ex post subsidy capacity, finite service quotas, and exact worst-case welfare loss. The reserve application optimizes additive bidder surplus for three bidders under a fixed redistribution rule. No distributional revenue optimum is claimed.

## Reproduction

Run in this directory with Bash. Dependencies are Lean and Mathlib 4.33.1, Python 3.10 or later, cached Tectonic resources, qpdf and Poppler. The recorded build used Python 3.14.8, Tectonic 0.17.0 and qpdf 12.4.2. The ignored local Lake cache link supplies prebuilt packages. On a different offline host, link .lake/packages to a populated cache matching lake-manifest.json first.

    sha256sum -c SHA256SUMS.txt
    source env.sh
    bash check_lean.sh
    python3 verify.py --pdf
    sha256sum -c SHA256SUMS.txt

The default invocation of verify.py needs only the Python standard library. It regenerates intervals.tex, reserves.tex, risks.tex and verification.txt. The --pdf option additionally rebuilds main.pdf offline with a fixed epoch, normalizes the trailer ID and checks pagination and path hygiene. The timestamp is a reproducibility constant. Byte identity was tested with the tools and cache above.

Mechanism.lean imports all six modules. Audit.lean requests the kernel dependencies for every theorem. The shell check rejects proof placeholders, admits, custom axioms, unchecked tokens and dependencies outside the three standard logical axioms. See axioms.txt for the per-declaration receipt. The formal mathematics starts with the transfers, reports and payoffs, using real arithmetic except for the scaled auction ledger. Page 11 maps the results to the proofs. The labelled sorting convention, examples, literature discussion and Python implementation are outside the kernel proofs.

## Prior work and scope

The graph test for implementability, the payment-equivalence criterion and the qualitative efficiency boundary on small grids are established results. The manuscript cites the relevant literature. Its proposed contributions concern the subsidy needed to guarantee selected trades, service quotas over finite lotteries, sharp welfare bounds, and the joint limits on Groves transfers and participation losses.

A lottery draws uniformly from a report-independent list of individually feasible rules. The results leave open the broader case of truthfulness in expectation. The three-bidder reserve minimizes worst-case bidder shortfall for the stated rebate rule. Other reserves may tie.

The manifest covers all distributed files other than itself. Lake dependency and build caches are excluded. Nothing is published by the scripts.
