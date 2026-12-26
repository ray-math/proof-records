import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range875Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range875Table : List Erdos1011PriceWitness := [
  ⟨875, 1, 6, 6, 46⟩,
  ⟨875, 2, 6, 4, 46⟩,
  ⟨875, 8, 6, 2, 44⟩,
  ⟨875, 9, 4, 6, 72⟩,
  ⟨875, 10, 6, 4, 76⟩,
  ⟨875, 32, 6, 4, 46⟩,
  ⟨875, 33, 4, 6, 72⟩,
  ⟨875, 34, 5, 6, 76⟩,
  ⟨875, 40, 6, 4, 76⟩,
  ⟨875, 41, 4, 6, 88⟩,
  ⟨875, 42, 4, 6, 94⟩,
  ⟨875, 64, 6, 4, 46⟩,
  ⟨875, 65, 4, 6, 72⟩,
  ⟨875, 66, 5, 6, 76⟩,
  ⟨875, 72, 6, 4, 74⟩,
  ⟨875, 73, 4, 6, 86⟩,
  ⟨875, 74, 4, 6, 92⟩,
  ⟨875, 256, 6, 4, 46⟩,
  ⟨875, 258, 5, 6, 76⟩,
  ⟨875, 264, 6, 4, 74⟩,
  ⟨875, 266, 4, 6, 92⟩,
  ⟨875, 288, 5, 6, 76⟩,
  ⟨875, 290, 4, 6, 90⟩,
  ⟨875, 296, 4, 6, 92⟩,
  ⟨875, 298, 4, 6, 100⟩,
  ⟨875, 320, 5, 6, 78⟩,
  ⟨875, 322, 4, 6, 94⟩,
  ⟨875, 328, 4, 6, 94⟩,
  ⟨875, 330, 4, 6, 102⟩,
  ⟨875, 512, 6, 6, 46⟩,
  ⟨875, 513, 4, 8, 66⟩,
  ⟨875, 514, 4, 6, 72⟩,
  ⟨875, 520, 4, 6, 72⟩,
  ⟨875, 521, 4, 8, 82⟩,
  ⟨875, 522, 4, 6, 88⟩,
  ⟨875, 544, 4, 6, 72⟩,
  ⟨875, 545, 3, 8, 82⟩,
  ⟨875, 546, 4, 8, 86⟩,
  ⟨875, 552, 4, 6, 88⟩,
  ⟨875, 553, 3, 8, 91⟩,
  ⟨875, 554, 4, 8, 96⟩,
  ⟨875, 576, 4, 6, 72⟩,
  ⟨875, 577, 3, 8, 80⟩,
  ⟨875, 578, 4, 8, 86⟩,
  ⟨875, 584, 4, 6, 86⟩,
  ⟨875, 585, 3, 8, 87⟩,
  ⟨875, 586, 4, 8, 94⟩,
  ⟨875, 768, 4, 6, 72⟩,
  ⟨875, 770, 4, 8, 86⟩,
  ⟨875, 776, 4, 6, 86⟩,
  ⟨875, 778, 4, 8, 94⟩,
  ⟨875, 800, 4, 8, 86⟩,
  ⟨875, 802, 4, 8, 92⟩,
  ⟨875, 808, 4, 8, 94⟩,
  ⟨875, 810, 4, 8, 96⟩,
  ⟨875, 832, 4, 8, 88⟩,
  ⟨875, 834, 4, 8, 96⟩,
  ⟨875, 840, 4, 8, 96⟩,
  ⟨875, 842, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range875Keys : erdos1011PriceS10A5L9Range875Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range875Domain 875 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range875Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range875Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range875 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range875Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range875Keys erdos1011PriceS10A5L9Range875Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range875
