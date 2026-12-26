import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange845Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange845Table : List Erdos1011PriceWitness := [
  ⟨845, 1, 8, 6, 46⟩,
  ⟨845, 4, 8, 6, 46⟩,
  ⟨845, 5, 6, 6, 76⟩,
  ⟨845, 8, 6, 6, 48⟩,
  ⟨845, 9, 6, 6, 74⟩,
  ⟨845, 64, 6, 6, 48⟩,
  ⟨845, 68, 6, 6, 74⟩,
  ⟨845, 72, 6, 8, 72⟩,
  ⟨845, 256, 6, 8, 46⟩,
  ⟨845, 257, 6, 8, 72⟩,
  ⟨845, 260, 6, 8, 72⟩,
  ⟨845, 261, 6, 8, 90⟩,
  ⟨845, 264, 6, 8, 72⟩,
  ⟨845, 265, 6, 8, 88⟩,
  ⟨845, 320, 6, 8, 72⟩,
  ⟨845, 324, 6, 8, 88⟩,
  ⟨845, 328, 6, 8, 88⟩,
  ⟨845, 512, 6, 8, 46⟩,
  ⟨845, 513, 6, 8, 72⟩,
  ⟨845, 516, 6, 8, 72⟩,
  ⟨845, 517, 6, 8, 90⟩,
  ⟨845, 520, 6, 8, 72⟩,
  ⟨845, 521, 6, 8, 88⟩,
  ⟨845, 576, 6, 8, 72⟩,
  ⟨845, 580, 6, 8, 88⟩,
  ⟨845, 584, 6, 8, 88⟩,
  ⟨845, 768, 6, 8, 72⟩,
  ⟨845, 769, 6, 10, 88⟩,
  ⟨845, 772, 6, 10, 88⟩,
  ⟨845, 773, 4, 10, 96⟩,
  ⟨845, 776, 4, 10, 86⟩,
  ⟨845, 777, 4, 10, 90⟩,
  ⟨845, 832, 4, 10, 86⟩,
  ⟨845, 836, 4, 10, 90⟩,
  ⟨845, 840, 4, 10, 86⟩,
  ⟨846, 2, 8, 6, 46⟩,
  ⟨846, 4, 6, 8, 48⟩,
  ⟨846, 8, 8, 6, 48⟩,
  ⟨846, 10, 6, 6, 76⟩,
  ⟨846, 64, 8, 4, 46⟩,
  ⟨846, 66, 6, 6, 76⟩,
  ⟨846, 68, 6, 8, 74⟩,
  ⟨846, 72, 6, 6, 74⟩,
  ⟨846, 74, 6, 8, 90⟩,
  ⟨846, 256, 6, 8, 48⟩,
  ⟨846, 258, 6, 8, 74⟩,
  ⟨846, 260, 6, 8, 74⟩,
  ⟨846, 264, 6, 8, 74⟩,
  ⟨846, 266, 6, 8, 90⟩,
  ⟨846, 320, 6, 8, 74⟩,
  ⟨846, 322, 6, 8, 90⟩,
  ⟨846, 324, 6, 8, 90⟩,
  ⟨846, 328, 6, 8, 88⟩,
  ⟨846, 330, 6, 8, 96⟩,
  ⟨846, 512, 6, 8, 48⟩,
  ⟨846, 514, 6, 8, 74⟩,
  ⟨846, 516, 6, 8, 74⟩,
  ⟨846, 520, 6, 8, 74⟩,
  ⟨846, 522, 6, 8, 90⟩,
  ⟨846, 576, 6, 8, 74⟩,
  ⟨846, 578, 6, 8, 90⟩,
  ⟨846, 580, 6, 8, 90⟩,
  ⟨846, 584, 6, 8, 88⟩,
  ⟨846, 586, 6, 8, 96⟩,
  ⟨846, 768, 6, 8, 74⟩,
  ⟨846, 770, 6, 10, 90⟩,
  ⟨846, 772, 4, 10, 86⟩,
  ⟨846, 776, 6, 10, 90⟩,
  ⟨846, 778, 4, 10, 96⟩,
  ⟨846, 832, 6, 8, 90⟩,
  ⟨846, 834, 6, 10, 96⟩,
  ⟨846, 836, 4, 10, 92⟩,
  ⟨846, 840, 6, 10, 94⟩,
  ⟨846, 842, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange845Keys : erdos1011PriceS10A6L7EdgeRange845Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange845Domain 845 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange845Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange845Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange845 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 847) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange845Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange845Keys erdos1011PriceS10A6L7EdgeRange845Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange845
