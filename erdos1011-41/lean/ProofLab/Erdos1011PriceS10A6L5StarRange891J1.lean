import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange891J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange891J1Table : List Erdos1011PriceWitness := [
  ⟨891, 577, 4, 8, 92⟩,
  ⟨891, 578, 4, 6, 90⟩,
  ⟨891, 584, 4, 6, 90⟩,
  ⟨891, 585, 4, 8, 106⟩,
  ⟨891, 586, 4, 8, 106⟩,
  ⟨891, 592, 4, 8, 92⟩,
  ⟨891, 594, 4, 8, 106⟩,
  ⟨891, 608, 4, 8, 92⟩,
  ⟨891, 609, 3, 10, 104⟩,
  ⟨891, 610, 3, 9, 106⟩,
  ⟨891, 616, 3, 9, 106⟩,
  ⟨891, 617, 3, 10, 112⟩,
  ⟨891, 618, 3, 10, 116⟩,
  ⟨891, 624, 3, 10, 104⟩,
  ⟨891, 626, 3, 10, 112⟩,
  ⟨891, 768, 4, 6, 70⟩,
  ⟨891, 769, 4, 8, 92⟩,
  ⟨891, 770, 4, 6, 90⟩,
  ⟨891, 776, 4, 6, 90⟩,
  ⟨891, 777, 4, 8, 106⟩,
  ⟨891, 778, 4, 8, 106⟩,
  ⟨891, 784, 4, 8, 92⟩,
  ⟨891, 786, 4, 8, 106⟩,
  ⟨891, 800, 4, 8, 92⟩,
  ⟨891, 801, 3, 10, 104⟩,
  ⟨891, 802, 3, 9, 106⟩,
  ⟨891, 808, 3, 9, 106⟩,
  ⟨891, 809, 3, 10, 112⟩,
  ⟨891, 810, 3, 10, 116⟩,
  ⟨891, 816, 3, 10, 104⟩,
  ⟨891, 818, 3, 10, 112⟩,
  ⟨891, 832, 4, 8, 92⟩,
  ⟨891, 833, 3, 10, 104⟩,
  ⟨891, 834, 3, 9, 106⟩,
  ⟨891, 840, 3, 9, 106⟩,
  ⟨891, 841, 3, 10, 112⟩,
  ⟨891, 842, 3, 10, 116⟩,
  ⟨891, 848, 3, 10, 104⟩,
  ⟨891, 850, 3, 10, 112⟩,
  ⟨891, 864, 2, 10, 100⟩,
  ⟨891, 865, 2, 12, 106⟩,
  ⟨891, 866, 2, 10, 104⟩,
  ⟨891, 872, 2, 10, 104⟩,
  ⟨891, 873, 0, 12, 104⟩,
  ⟨891, 874, 0, 12, 104⟩,
  ⟨891, 880, 2, 12, 106⟩,
  ⟨891, 882, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange891J1Keys : erdos1011PriceS10A6L5StarRange891J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange891J1Domain 891 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange891J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange891J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange891J1 {R J : Nat}
    (hR : 891 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange891J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange891J1Keys erdos1011PriceS10A6L5StarRange891J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange891J1
