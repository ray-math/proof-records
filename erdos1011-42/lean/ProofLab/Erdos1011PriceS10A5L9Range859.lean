import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range859Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range859Table : List Erdos1011PriceWitness := [
  ⟨859, 1, 6, 6, 46⟩,
  ⟨859, 2, 6, 4, 46⟩,
  ⟨859, 8, 6, 4, 46⟩,
  ⟨859, 9, 4, 6, 72⟩,
  ⟨859, 10, 5, 6, 78⟩,
  ⟨859, 16, 6, 4, 46⟩,
  ⟨859, 17, 4, 6, 72⟩,
  ⟨859, 18, 5, 6, 76⟩,
  ⟨859, 64, 6, 2, 44⟩,
  ⟨859, 65, 4, 6, 72⟩,
  ⟨859, 66, 6, 4, 74⟩,
  ⟨859, 72, 6, 4, 74⟩,
  ⟨859, 73, 4, 6, 86⟩,
  ⟨859, 74, 4, 6, 94⟩,
  ⟨859, 80, 6, 4, 76⟩,
  ⟨859, 81, 4, 6, 88⟩,
  ⟨859, 82, 4, 6, 92⟩,
  ⟨859, 256, 6, 4, 46⟩,
  ⟨859, 258, 5, 6, 76⟩,
  ⟨859, 264, 5, 6, 76⟩,
  ⟨859, 266, 4, 6, 94⟩,
  ⟨859, 272, 5, 6, 76⟩,
  ⟨859, 274, 4, 6, 90⟩,
  ⟨859, 320, 6, 4, 76⟩,
  ⟨859, 322, 4, 6, 92⟩,
  ⟨859, 328, 4, 6, 92⟩,
  ⟨859, 330, 4, 6, 102⟩,
  ⟨859, 336, 4, 6, 94⟩,
  ⟨859, 338, 4, 6, 100⟩,
  ⟨859, 512, 6, 6, 46⟩,
  ⟨859, 513, 4, 8, 66⟩,
  ⟨859, 514, 4, 6, 72⟩,
  ⟨859, 520, 4, 6, 72⟩,
  ⟨859, 521, 3, 8, 80⟩,
  ⟨859, 522, 4, 8, 88⟩,
  ⟨859, 528, 4, 6, 72⟩,
  ⟨859, 529, 3, 8, 82⟩,
  ⟨859, 530, 4, 8, 86⟩,
  ⟨859, 576, 4, 6, 72⟩,
  ⟨859, 577, 4, 8, 82⟩,
  ⟨859, 578, 4, 6, 86⟩,
  ⟨859, 584, 4, 6, 86⟩,
  ⟨859, 585, 3, 8, 87⟩,
  ⟨859, 586, 4, 8, 96⟩,
  ⟨859, 592, 4, 6, 88⟩,
  ⟨859, 593, 3, 8, 91⟩,
  ⟨859, 594, 4, 8, 94⟩,
  ⟨859, 768, 4, 6, 72⟩,
  ⟨859, 770, 4, 8, 86⟩,
  ⟨859, 776, 4, 8, 86⟩,
  ⟨859, 778, 4, 8, 96⟩,
  ⟨859, 784, 4, 8, 86⟩,
  ⟨859, 786, 4, 8, 92⟩,
  ⟨859, 832, 4, 6, 88⟩,
  ⟨859, 834, 4, 8, 94⟩,
  ⟨859, 840, 4, 8, 94⟩,
  ⟨859, 842, 4, 8, 98⟩,
  ⟨859, 848, 4, 8, 96⟩,
  ⟨859, 850, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range859Keys : erdos1011PriceS10A5L9Range859Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range859Domain 859 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range859Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range859Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range859 {R J : Nat}
    (hR : 859 ≤ R ∧ R < 860) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range859Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range859Keys erdos1011PriceS10A5L9Range859Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range859
