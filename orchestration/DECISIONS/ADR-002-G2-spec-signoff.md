# ADR-002: Gate G2, spec sign-off (spec v3)

Date: 2026-12-18. Status: accepted by the student.

## Decision
The student approved the specification on two occasions:
- Conditionally on 2026-12-17: "As long as those choices will hold up under academic review go ahead".
- Finally on 2026-12-18: "Approve all".

The condition was tested by two independent academic-defensibility reviews: R-002 (Antigravity) and R-003 (Claude
worker). They agreed that choices 1-6 in `orchestration/G2_SIGNOFF.md` hold with mitigations and that choice 7 did
not hold as written in v2. Spec v3 fixes choice 7.

Approved:
1. **Spec v3 (R-003 section 3).** The general latency-composition statement gains the hypothesis `NoSpurious` (a
   stage never outputs more beats than it has accepted). Closure statements are added for Capacity, OutStable,
   NonVacuous and the whole `StreamContract`. `SeqRefinesStatement` and `SeqLatencyStallStatement` are unchanged.
2. **Headline theorem.** The stall-based composition statement (`SeqLatencyStallStatement`) is the paper's headline
   composition theorem.
3. **(a) Arbiter.** Bounded wait assumes, about the sources, a packet-end flag, a maximum packet length P, and a
   bound on intra-packet gaps. The real `axis_arb_mux` can starve other ports when a source pauses mid-packet; that
   is reported as a finding (RQ5).
4. **(b) Credit.** Credit liveness assumes honest credit return. Credit safety needs no such assumption.
5. **(c) Credit constants.** The sweep-derived stall constant R + d and threshold C0 ≥ L0 + R + d are proof targets.
   Tightness is claimed only where proved: so far d = 1. For d = 2 the threshold is claimed only as sufficient.
6. **(d) Beat-map composition.** Composition of two beat-mapped stages is in scope, because `parser_top` is
   internally `moldudp64_rx` followed by `itch_parser`.

## Consequences
- Once v3 is applied, the statements in `StreamLib/Spec/` are locked by `spec.lock`. Further changes need an ADR the
  student approves.
- The mitigations for choices 1-6 (R-002, R-003) become proof obligations and wording requirements, tracked in
  `orchestration/STATUS.md`.
- Proof work against the contracts may begin.

## Evidence
`orchestration/reviews/R-001.md`, `R-002.md`, `R-003.md`; counterexample `orchestration/reviews/R-003/Exp1_SeqGeneralRefuted.lean`.
