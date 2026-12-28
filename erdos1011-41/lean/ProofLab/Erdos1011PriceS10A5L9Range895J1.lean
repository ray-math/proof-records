import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range895J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (584 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range895J1Table : List Erdos1011PriceWitness := [
  ⟨895, 584, 3, 5, 76⟩,
  ⟨895, 585, 2, 6, 86⟩,
  ⟨895, 586, 2, 6, 94⟩,
  ⟨895, 592, 3, 5, 76⟩,
  ⟨895, 593, 2, 6, 90⟩,
  ⟨895, 594, 2, 6, 92⟩,
  ⟨895, 596, 2, 8, 94⟩,
  ⟨895, 597, 2, 8, 98⟩,
  ⟨895, 768, 3, 3, 56⟩,
  ⟨895, 770, 3, 5, 76⟩,
  ⟨895, 772, 3, 5, 76⟩,
  ⟨895, 776, 3, 5, 76⟩,
  ⟨895, 778, 2, 8, 94⟩,
  ⟨895, 784, 3, 5, 76⟩,
  ⟨895, 786, 2, 6, 92⟩,
  ⟨895, 788, 2, 6, 94⟩,
  ⟨895, 800, 3, 5, 76⟩,
  ⟨895, 802, 2, 6, 90⟩,
  ⟨895, 804, 2, 6, 86⟩,
  ⟨895, 808, 2, 8, 90⟩,
  ⟨895, 810, 2, 8, 98⟩,
  ⟨895, 832, 3, 5, 76⟩,
  ⟨895, 834, 3, 6, 93⟩,
  ⟨895, 836, 3, 6, 92⟩,
  ⟨895, 840, 3, 6, 92⟩,
  ⟨895, 842, 2, 8, 104⟩,
  ⟨895, 848, 3, 6, 93⟩,
  ⟨895, 850, 2, 8, 104⟩,
  ⟨895, 852, 2, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range895J1Keys : erdos1011PriceS10A5L9Range895J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range895J1Domain 895 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range895J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range895J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range895J1 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 584 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range895J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range895J1Keys erdos1011PriceS10A5L9Range895J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range895J1
