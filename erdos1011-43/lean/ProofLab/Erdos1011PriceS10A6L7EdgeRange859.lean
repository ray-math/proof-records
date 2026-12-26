import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange859Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange859Table : List Erdos1011PriceWitness := [
  ⟨859, 1, 6, 6, 48⟩,
  ⟨859, 2, 6, 4, 48⟩,
  ⟨859, 8, 6, 4, 48⟩,
  ⟨859, 9, 6, 6, 80⟩,
  ⟨859, 10, 6, 6, 80⟩,
  ⟨859, 16, 6, 4, 48⟩,
  ⟨859, 17, 6, 6, 80⟩,
  ⟨859, 18, 6, 6, 78⟩,
  ⟨859, 64, 6, 4, 48⟩,
  ⟨859, 66, 6, 6, 78⟩,
  ⟨859, 72, 6, 6, 78⟩,
  ⟨859, 74, 6, 6, 100⟩,
  ⟨859, 80, 6, 6, 80⟩,
  ⟨859, 82, 6, 6, 100⟩,
  ⟨859, 256, 6, 6, 48⟩,
  ⟨859, 257, 4, 8, 76⟩,
  ⟨859, 258, 6, 6, 80⟩,
  ⟨859, 264, 6, 6, 80⟩,
  ⟨859, 265, 4, 8, 92⟩,
  ⟨859, 266, 4, 8, 100⟩,
  ⟨859, 272, 6, 6, 80⟩,
  ⟨859, 273, 4, 8, 92⟩,
  ⟨859, 274, 4, 8, 98⟩,
  ⟨859, 320, 6, 6, 80⟩,
  ⟨859, 322, 4, 8, 98⟩,
  ⟨859, 328, 4, 8, 98⟩,
  ⟨859, 330, 4, 8, 108⟩,
  ⟨859, 336, 4, 8, 100⟩,
  ⟨859, 338, 4, 8, 108⟩,
  ⟨859, 512, 6, 6, 48⟩,
  ⟨859, 513, 4, 8, 76⟩,
  ⟨859, 514, 6, 6, 80⟩,
  ⟨859, 520, 6, 6, 80⟩,
  ⟨859, 521, 4, 8, 92⟩,
  ⟨859, 522, 4, 8, 100⟩,
  ⟨859, 528, 6, 6, 80⟩,
  ⟨859, 529, 4, 8, 92⟩,
  ⟨859, 530, 4, 8, 98⟩,
  ⟨859, 576, 6, 6, 80⟩,
  ⟨859, 578, 4, 8, 98⟩,
  ⟨859, 584, 4, 8, 98⟩,
  ⟨859, 586, 4, 8, 108⟩,
  ⟨859, 592, 4, 8, 100⟩,
  ⟨859, 594, 4, 8, 108⟩,
  ⟨859, 768, 4, 8, 76⟩,
  ⟨859, 769, 4, 10, 88⟩,
  ⟨859, 770, 4, 8, 92⟩,
  ⟨859, 776, 4, 8, 92⟩,
  ⟨859, 777, 3, 10, 97⟩,
  ⟨859, 778, 4, 10, 104⟩,
  ⟨859, 784, 4, 8, 92⟩,
  ⟨859, 785, 3, 10, 97⟩,
  ⟨859, 786, 4, 8, 102⟩,
  ⟨859, 832, 4, 8, 92⟩,
  ⟨859, 834, 4, 8, 102⟩,
  ⟨859, 840, 4, 8, 102⟩,
  ⟨859, 842, 4, 10, 106⟩,
  ⟨859, 848, 4, 10, 104⟩,
  ⟨859, 850, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange859Keys : erdos1011PriceS10A6L7EdgeRange859Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange859Domain 859 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange859Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange859Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange859 {R J : Nat}
    (hR : 859 ≤ R ∧ R < 860) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange859Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange859Keys erdos1011PriceS10A6L7EdgeRange859Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange859
