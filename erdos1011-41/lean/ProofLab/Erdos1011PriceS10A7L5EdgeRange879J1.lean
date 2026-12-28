import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange879J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange879J1Table : List Erdos1011PriceWitness := [
  ⟨879, 577, 4, 6, 90⟩,
  ⟨879, 578, 4, 8, 92⟩,
  ⟨879, 580, 4, 8, 92⟩,
  ⟨879, 581, 4, 8, 106⟩,
  ⟨879, 584, 4, 6, 90⟩,
  ⟨879, 585, 4, 8, 106⟩,
  ⟨879, 586, 4, 8, 106⟩,
  ⟨879, 608, 4, 8, 92⟩,
  ⟨879, 609, 3, 9, 106⟩,
  ⟨879, 610, 3, 10, 105⟩,
  ⟨879, 612, 3, 10, 105⟩,
  ⟨879, 613, 3, 10, 114⟩,
  ⟨879, 616, 3, 9, 106⟩,
  ⟨879, 617, 3, 10, 117⟩,
  ⟨879, 618, 3, 10, 114⟩,
  ⟨879, 768, 4, 6, 70⟩,
  ⟨879, 769, 4, 6, 90⟩,
  ⟨879, 770, 4, 8, 92⟩,
  ⟨879, 772, 4, 8, 92⟩,
  ⟨879, 773, 4, 8, 106⟩,
  ⟨879, 776, 4, 6, 90⟩,
  ⟨879, 777, 4, 8, 106⟩,
  ⟨879, 778, 4, 8, 106⟩,
  ⟨879, 800, 4, 8, 92⟩,
  ⟨879, 801, 3, 9, 106⟩,
  ⟨879, 802, 3, 10, 105⟩,
  ⟨879, 804, 3, 10, 105⟩,
  ⟨879, 805, 3, 10, 114⟩,
  ⟨879, 808, 3, 9, 106⟩,
  ⟨879, 809, 3, 10, 117⟩,
  ⟨879, 810, 3, 10, 114⟩,
  ⟨879, 832, 4, 8, 92⟩,
  ⟨879, 833, 3, 9, 106⟩,
  ⟨879, 834, 3, 10, 105⟩,
  ⟨879, 836, 3, 10, 105⟩,
  ⟨879, 837, 3, 10, 114⟩,
  ⟨879, 840, 3, 9, 106⟩,
  ⟨879, 841, 3, 10, 117⟩,
  ⟨879, 842, 3, 10, 114⟩,
  ⟨879, 864, 2, 10, 104⟩,
  ⟨879, 865, 2, 12, 110⟩,
  ⟨879, 866, 2, 12, 108⟩,
  ⟨879, 868, 2, 12, 108⟩,
  ⟨879, 869, 1, 12, 112⟩,
  ⟨879, 872, 2, 12, 110⟩,
  ⟨879, 873, 0, 12, 114⟩,
  ⟨879, 874, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange879J1Keys : erdos1011PriceS10A7L5EdgeRange879J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange879J1Domain 879 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange879J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange879J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange879J1 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange879J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange879J1Keys erdos1011PriceS10A7L5EdgeRange879J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange879J1
