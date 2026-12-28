import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range957J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (648 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 648, 4, 8, 90⟩,
  ⟨957, 649, 3, 8, 102⟩,
  ⟨957, 656, 4, 8, 90⟩,
  ⟨957, 660, 3, 8, 102⟩,
  ⟨957, 672, 3, 8, 90⟩,
  ⟨957, 673, 3, 8, 100⟩,
  ⟨957, 676, 3, 8, 100⟩,
  ⟨957, 680, 3, 8, 94⟩,
  ⟨957, 688, 3, 8, 94⟩,
  ⟨957, 768, 4, 6, 70⟩,
  ⟨957, 769, 4, 6, 90⟩,
  ⟨957, 772, 4, 6, 90⟩,
  ⟨957, 773, 4, 8, 104⟩,
  ⟨957, 776, 4, 8, 90⟩,
  ⟨957, 777, 3, 8, 102⟩,
  ⟨957, 784, 4, 8, 90⟩,
  ⟨957, 788, 3, 8, 102⟩,
  ⟨957, 800, 3, 8, 90⟩,
  ⟨957, 801, 3, 8, 100⟩,
  ⟨957, 804, 3, 8, 100⟩,
  ⟨957, 808, 3, 8, 94⟩,
  ⟨957, 816, 3, 8, 94⟩,
  ⟨957, 896, 3, 8, 90⟩,
  ⟨957, 897, 3, 8, 100⟩,
  ⟨957, 900, 3, 8, 100⟩,
  ⟨957, 904, 3, 8, 94⟩,
  ⟨957, 912, 3, 8, 94⟩,
  ⟨957, 928, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range957J1Keys : erdos1011PriceS10A4L5Range957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range957J1Domain 957 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 648 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range957J1Keys erdos1011PriceS10A4L5Range957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range957J1
