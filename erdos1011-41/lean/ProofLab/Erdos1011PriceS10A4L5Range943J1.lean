import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range943J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (645 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 645, 3, 8, 102⟩,
  ⟨943, 648, 4, 6, 90⟩,
  ⟨943, 649, 4, 8, 104⟩,
  ⟨943, 650, 3, 8, 102⟩,
  ⟨943, 672, 3, 8, 90⟩,
  ⟨943, 673, 3, 8, 100⟩,
  ⟨943, 674, 3, 8, 94⟩,
  ⟨943, 676, 3, 8, 94⟩,
  ⟨943, 680, 3, 8, 100⟩,
  ⟨943, 768, 4, 6, 70⟩,
  ⟨943, 769, 4, 6, 90⟩,
  ⟨943, 770, 4, 8, 90⟩,
  ⟨943, 772, 4, 8, 90⟩,
  ⟨943, 773, 3, 8, 102⟩,
  ⟨943, 776, 4, 6, 90⟩,
  ⟨943, 777, 4, 8, 104⟩,
  ⟨943, 778, 3, 8, 102⟩,
  ⟨943, 800, 3, 8, 90⟩,
  ⟨943, 801, 3, 8, 100⟩,
  ⟨943, 802, 3, 8, 94⟩,
  ⟨943, 804, 3, 8, 94⟩,
  ⟨943, 808, 3, 8, 100⟩,
  ⟨943, 896, 3, 8, 90⟩,
  ⟨943, 897, 3, 8, 100⟩,
  ⟨943, 898, 3, 8, 94⟩,
  ⟨943, 900, 3, 8, 94⟩,
  ⟨943, 904, 3, 8, 100⟩,
  ⟨943, 928, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range943J1Keys : erdos1011PriceS10A4L5Range943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range943J1Domain 943 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 645 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range943J1Keys erdos1011PriceS10A4L5Range943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range943J1
