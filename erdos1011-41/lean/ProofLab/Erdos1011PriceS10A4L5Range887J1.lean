import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range887J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (581 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range887J1Table : List Erdos1011PriceWitness := [
  ⟨887, 581, 3, 8, 102⟩,
  ⟨887, 592, 4, 6, 90⟩,
  ⟨887, 594, 3, 8, 102⟩,
  ⟨887, 596, 4, 8, 104⟩,
  ⟨887, 608, 3, 8, 90⟩,
  ⟨887, 609, 3, 8, 94⟩,
  ⟨887, 610, 3, 8, 94⟩,
  ⟨887, 612, 3, 8, 100⟩,
  ⟨887, 624, 3, 8, 100⟩,
  ⟨887, 768, 4, 6, 70⟩,
  ⟨887, 769, 4, 8, 90⟩,
  ⟨887, 770, 4, 8, 90⟩,
  ⟨887, 772, 4, 6, 90⟩,
  ⟨887, 773, 3, 8, 102⟩,
  ⟨887, 784, 4, 6, 90⟩,
  ⟨887, 786, 3, 8, 102⟩,
  ⟨887, 788, 4, 8, 104⟩,
  ⟨887, 800, 3, 8, 90⟩,
  ⟨887, 801, 3, 8, 94⟩,
  ⟨887, 802, 3, 8, 94⟩,
  ⟨887, 804, 3, 8, 100⟩,
  ⟨887, 816, 3, 8, 100⟩,
  ⟨887, 832, 3, 8, 90⟩,
  ⟨887, 833, 3, 8, 94⟩,
  ⟨887, 834, 3, 8, 94⟩,
  ⟨887, 836, 3, 8, 100⟩,
  ⟨887, 848, 3, 8, 100⟩,
  ⟨887, 864, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range887J1Keys : erdos1011PriceS10A4L5Range887J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range887J1Domain 887 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range887J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range887J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range887J1 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 581 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range887J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range887J1Keys erdos1011PriceS10A4L5Range887J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range887J1
