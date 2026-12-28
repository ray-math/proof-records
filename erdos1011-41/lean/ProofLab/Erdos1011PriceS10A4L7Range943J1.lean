import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range943J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (645 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 645, 3, 8, 93⟩,
  ⟨943, 648, 3, 6, 87⟩,
  ⟨943, 649, 3, 6, 99⟩,
  ⟨943, 650, 3, 8, 93⟩,
  ⟨943, 672, 3, 6, 86⟩,
  ⟨943, 673, 3, 6, 98⟩,
  ⟨943, 674, 3, 8, 94⟩,
  ⟨943, 676, 3, 8, 94⟩,
  ⟨943, 680, 3, 6, 98⟩,
  ⟨943, 768, 4, 6, 68⟩,
  ⟨943, 769, 3, 6, 87⟩,
  ⟨943, 770, 3, 8, 83⟩,
  ⟨943, 772, 3, 8, 83⟩,
  ⟨943, 773, 3, 8, 93⟩,
  ⟨943, 776, 3, 6, 87⟩,
  ⟨943, 777, 3, 6, 99⟩,
  ⟨943, 778, 3, 8, 93⟩,
  ⟨943, 800, 3, 6, 86⟩,
  ⟨943, 801, 3, 6, 98⟩,
  ⟨943, 802, 3, 8, 94⟩,
  ⟨943, 804, 3, 8, 94⟩,
  ⟨943, 808, 3, 6, 98⟩,
  ⟨943, 896, 2, 8, 78⟩,
  ⟨943, 897, 2, 8, 84⟩,
  ⟨943, 898, 2, 8, 78⟩,
  ⟨943, 900, 2, 8, 78⟩,
  ⟨943, 904, 2, 8, 84⟩,
  ⟨943, 928, 2, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range943J1Keys : erdos1011PriceS10A4L7Range943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range943J1Domain 943 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 645 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range943J1Keys erdos1011PriceS10A4L7Range943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range943J1
