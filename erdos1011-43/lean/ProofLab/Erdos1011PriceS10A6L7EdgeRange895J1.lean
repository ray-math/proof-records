import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange895J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (580 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange895J1Table : List Erdos1011PriceWitness := [
  ⟨895, 580, 3, 6, 82⟩,
  ⟨895, 584, 3, 6, 82⟩,
  ⟨895, 586, 3, 8, 100⟩,
  ⟨895, 592, 3, 7, 82⟩,
  ⟨895, 594, 3, 8, 100⟩,
  ⟨895, 596, 3, 8, 100⟩,
  ⟨895, 768, 3, 5, 60⟩,
  ⟨895, 769, 3, 7, 82⟩,
  ⟨895, 770, 3, 7, 82⟩,
  ⟨895, 772, 3, 7, 82⟩,
  ⟨895, 773, 3, 8, 101⟩,
  ⟨895, 776, 3, 7, 82⟩,
  ⟨895, 777, 3, 8, 100⟩,
  ⟨895, 778, 3, 8, 101⟩,
  ⟨895, 784, 3, 7, 82⟩,
  ⟨895, 785, 3, 8, 100⟩,
  ⟨895, 786, 3, 8, 100⟩,
  ⟨895, 788, 3, 8, 101⟩,
  ⟨895, 789, 2, 10, 114⟩,
  ⟨895, 800, 3, 7, 82⟩,
  ⟨895, 801, 3, 8, 101⟩,
  ⟨895, 802, 3, 8, 100⟩,
  ⟨895, 804, 3, 8, 100⟩,
  ⟨895, 805, 2, 10, 114⟩,
  ⟨895, 808, 3, 8, 101⟩,
  ⟨895, 809, 2, 10, 114⟩,
  ⟨895, 810, 2, 10, 114⟩,
  ⟨895, 832, 3, 7, 82⟩,
  ⟨895, 834, 3, 8, 101⟩,
  ⟨895, 836, 3, 8, 100⟩,
  ⟨895, 840, 3, 8, 100⟩,
  ⟨895, 842, 2, 10, 114⟩,
  ⟨895, 848, 3, 8, 101⟩,
  ⟨895, 850, 2, 10, 114⟩,
  ⟨895, 852, 2, 10, 114⟩]

theorem erdos1011PriceS10A6L7EdgeRange895J1Keys : erdos1011PriceS10A6L7EdgeRange895J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange895J1Domain 895 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange895J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange895J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange895J1 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 580 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange895J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange895J1Keys erdos1011PriceS10A6L7EdgeRange895J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange895J1
