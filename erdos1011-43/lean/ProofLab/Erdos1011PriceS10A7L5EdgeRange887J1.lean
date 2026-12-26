import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange887J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange887J1Table : List Erdos1011PriceWitness := [
  ⟨887, 577, 4, 8, 92⟩,
  ⟨887, 578, 4, 8, 92⟩,
  ⟨887, 580, 4, 6, 90⟩,
  ⟨887, 581, 4, 8, 106⟩,
  ⟨887, 592, 4, 6, 90⟩,
  ⟨887, 594, 4, 8, 106⟩,
  ⟨887, 596, 4, 8, 106⟩,
  ⟨887, 608, 4, 8, 92⟩,
  ⟨887, 609, 3, 10, 105⟩,
  ⟨887, 610, 3, 10, 105⟩,
  ⟨887, 612, 3, 9, 106⟩,
  ⟨887, 613, 3, 10, 114⟩,
  ⟨887, 624, 3, 9, 106⟩,
  ⟨887, 626, 3, 10, 114⟩,
  ⟨887, 628, 3, 10, 117⟩,
  ⟨887, 768, 4, 6, 70⟩,
  ⟨887, 769, 4, 8, 92⟩,
  ⟨887, 770, 4, 8, 92⟩,
  ⟨887, 772, 4, 6, 90⟩,
  ⟨887, 773, 4, 8, 106⟩,
  ⟨887, 784, 4, 6, 90⟩,
  ⟨887, 786, 4, 8, 106⟩,
  ⟨887, 788, 4, 8, 106⟩,
  ⟨887, 800, 4, 8, 92⟩,
  ⟨887, 801, 3, 10, 105⟩,
  ⟨887, 802, 3, 10, 105⟩,
  ⟨887, 804, 3, 9, 106⟩,
  ⟨887, 805, 3, 10, 114⟩,
  ⟨887, 816, 3, 9, 106⟩,
  ⟨887, 818, 3, 10, 114⟩,
  ⟨887, 820, 3, 10, 117⟩,
  ⟨887, 832, 4, 8, 92⟩,
  ⟨887, 833, 3, 10, 105⟩,
  ⟨887, 834, 3, 10, 105⟩,
  ⟨887, 836, 3, 9, 106⟩,
  ⟨887, 837, 3, 10, 114⟩,
  ⟨887, 848, 3, 9, 106⟩,
  ⟨887, 850, 3, 10, 114⟩,
  ⟨887, 852, 3, 10, 117⟩,
  ⟨887, 864, 2, 10, 104⟩,
  ⟨887, 865, 2, 12, 108⟩,
  ⟨887, 866, 2, 12, 108⟩,
  ⟨887, 868, 2, 12, 110⟩,
  ⟨887, 869, 1, 12, 112⟩,
  ⟨887, 880, 2, 12, 110⟩,
  ⟨887, 882, 1, 12, 112⟩,
  ⟨887, 884, 0, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange887J1Keys : erdos1011PriceS10A7L5EdgeRange887J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange887J1Domain 887 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange887J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange887J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange887J1 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange887J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange887J1Keys erdos1011PriceS10A7L5EdgeRange887J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange887J1
