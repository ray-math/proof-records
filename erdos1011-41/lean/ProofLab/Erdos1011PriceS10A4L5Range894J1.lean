import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range894J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (586 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range894J1Table : List Erdos1011PriceWitness := [
  ⟨894, 586, 3, 8, 102⟩,
  ⟨894, 592, 4, 6, 90⟩,
  ⟨894, 594, 4, 8, 104⟩,
  ⟨894, 596, 3, 8, 102⟩,
  ⟨894, 608, 3, 8, 90⟩,
  ⟨894, 610, 3, 8, 100⟩,
  ⟨894, 612, 3, 8, 94⟩,
  ⟨894, 616, 3, 8, 94⟩,
  ⟨894, 624, 3, 8, 100⟩,
  ⟨894, 768, 4, 6, 70⟩,
  ⟨894, 770, 4, 6, 90⟩,
  ⟨894, 772, 4, 8, 90⟩,
  ⟨894, 776, 4, 8, 90⟩,
  ⟨894, 778, 3, 8, 102⟩,
  ⟨894, 784, 4, 6, 90⟩,
  ⟨894, 786, 4, 8, 104⟩,
  ⟨894, 788, 3, 8, 102⟩,
  ⟨894, 800, 3, 8, 90⟩,
  ⟨894, 802, 3, 8, 100⟩,
  ⟨894, 804, 3, 8, 94⟩,
  ⟨894, 808, 3, 8, 94⟩,
  ⟨894, 816, 3, 8, 100⟩,
  ⟨894, 832, 3, 8, 90⟩,
  ⟨894, 834, 3, 8, 100⟩,
  ⟨894, 836, 3, 8, 94⟩,
  ⟨894, 840, 3, 8, 94⟩,
  ⟨894, 848, 3, 8, 100⟩,
  ⟨894, 864, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range894J1Keys : erdos1011PriceS10A4L5Range894J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range894J1Domain 894 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range894J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range894J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range894J1 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 586 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range894J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range894J1Keys erdos1011PriceS10A4L5Range894J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range894J1
