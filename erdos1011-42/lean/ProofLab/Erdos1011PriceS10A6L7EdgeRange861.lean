import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange861Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange861Table : List Erdos1011PriceWitness := [
  ⟨861, 1, 6, 4, 48⟩,
  ⟨861, 4, 6, 4, 48⟩,
  ⟨861, 5, 6, 6, 80⟩,
  ⟨861, 8, 6, 6, 48⟩,
  ⟨861, 9, 6, 6, 80⟩,
  ⟨861, 16, 6, 4, 48⟩,
  ⟨861, 17, 6, 6, 78⟩,
  ⟨861, 20, 6, 6, 78⟩,
  ⟨861, 21, 6, 6, 100⟩,
  ⟨861, 64, 6, 4, 48⟩,
  ⟨861, 68, 6, 6, 78⟩,
  ⟨861, 72, 6, 6, 80⟩,
  ⟨861, 80, 6, 6, 80⟩,
  ⟨861, 84, 6, 6, 100⟩,
  ⟨861, 256, 6, 6, 48⟩,
  ⟨861, 257, 6, 6, 80⟩,
  ⟨861, 260, 6, 6, 80⟩,
  ⟨861, 261, 4, 8, 100⟩,
  ⟨861, 264, 4, 8, 76⟩,
  ⟨861, 265, 4, 8, 92⟩,
  ⟨861, 272, 6, 6, 80⟩,
  ⟨861, 273, 4, 8, 98⟩,
  ⟨861, 276, 4, 8, 98⟩,
  ⟨861, 277, 4, 8, 108⟩,
  ⟨861, 320, 6, 6, 80⟩,
  ⟨861, 324, 4, 8, 98⟩,
  ⟨861, 328, 4, 8, 92⟩,
  ⟨861, 336, 4, 8, 100⟩,
  ⟨861, 340, 4, 8, 108⟩,
  ⟨861, 512, 6, 6, 48⟩,
  ⟨861, 513, 6, 6, 80⟩,
  ⟨861, 516, 6, 6, 80⟩,
  ⟨861, 517, 4, 8, 100⟩,
  ⟨861, 520, 4, 8, 76⟩,
  ⟨861, 521, 4, 8, 92⟩,
  ⟨861, 528, 6, 6, 80⟩,
  ⟨861, 529, 4, 8, 98⟩,
  ⟨861, 532, 4, 8, 98⟩,
  ⟨861, 533, 4, 8, 108⟩,
  ⟨861, 576, 6, 6, 80⟩,
  ⟨861, 580, 4, 8, 98⟩,
  ⟨861, 584, 4, 8, 92⟩,
  ⟨861, 592, 4, 8, 100⟩,
  ⟨861, 596, 4, 8, 108⟩,
  ⟨861, 768, 4, 8, 76⟩,
  ⟨861, 769, 4, 8, 92⟩,
  ⟨861, 772, 4, 8, 92⟩,
  ⟨861, 773, 4, 10, 104⟩,
  ⟨861, 776, 4, 10, 88⟩,
  ⟨861, 777, 3, 10, 97⟩,
  ⟨861, 784, 4, 8, 92⟩,
  ⟨861, 785, 4, 8, 102⟩,
  ⟨861, 788, 4, 8, 102⟩,
  ⟨861, 789, 4, 10, 106⟩,
  ⟨861, 832, 4, 8, 92⟩,
  ⟨861, 836, 4, 8, 102⟩,
  ⟨861, 840, 3, 10, 97⟩,
  ⟨861, 848, 4, 10, 104⟩,
  ⟨861, 852, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange861Keys : erdos1011PriceS10A6L7EdgeRange861Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange861Domain 861 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange861Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange861Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange861 {R J : Nat}
    (hR : 861 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange861Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange861Keys erdos1011PriceS10A6L7EdgeRange861Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange861
