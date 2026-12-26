import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range934Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range934Table : List Erdos1011PriceWitness := [
  ⟨934, 2, 6, 6, 44⟩,
  ⟨934, 4, 6, 6, 44⟩,
  ⟨934, 32, 6, 6, 44⟩,
  ⟨934, 34, 6, 8, 70⟩,
  ⟨934, 36, 6, 8, 70⟩,
  ⟨934, 128, 6, 6, 44⟩,
  ⟨934, 130, 6, 8, 70⟩,
  ⟨934, 132, 6, 8, 70⟩,
  ⟨934, 160, 6, 8, 70⟩,
  ⟨934, 162, 6, 8, 88⟩,
  ⟨934, 164, 6, 8, 88⟩,
  ⟨934, 256, 6, 6, 44⟩,
  ⟨934, 258, 6, 8, 70⟩,
  ⟨934, 260, 6, 8, 70⟩,
  ⟨934, 288, 6, 8, 70⟩,
  ⟨934, 290, 6, 8, 88⟩,
  ⟨934, 292, 6, 8, 88⟩,
  ⟨934, 384, 6, 8, 70⟩,
  ⟨934, 386, 6, 8, 88⟩,
  ⟨934, 388, 6, 8, 88⟩,
  ⟨934, 416, 4, 10, 86⟩,
  ⟨934, 418, 4, 10, 88⟩,
  ⟨934, 420, 4, 10, 88⟩,
  ⟨934, 512, 6, 6, 44⟩,
  ⟨934, 514, 6, 8, 70⟩,
  ⟨934, 516, 6, 8, 70⟩,
  ⟨934, 544, 6, 8, 70⟩,
  ⟨934, 546, 6, 8, 88⟩,
  ⟨934, 548, 6, 8, 88⟩,
  ⟨934, 640, 6, 8, 70⟩,
  ⟨934, 642, 6, 8, 88⟩,
  ⟨934, 644, 6, 8, 88⟩,
  ⟨934, 672, 4, 10, 86⟩,
  ⟨934, 674, 4, 10, 88⟩,
  ⟨934, 676, 4, 10, 88⟩,
  ⟨934, 768, 6, 8, 70⟩,
  ⟨934, 770, 6, 8, 88⟩,
  ⟨934, 772, 6, 8, 88⟩,
  ⟨934, 800, 4, 10, 86⟩,
  ⟨934, 802, 4, 10, 88⟩,
  ⟨934, 804, 4, 10, 88⟩,
  ⟨934, 896, 4, 10, 86⟩,
  ⟨934, 898, 4, 10, 88⟩,
  ⟨934, 900, 4, 10, 88⟩,
  ⟨934, 928, 4, 10, 80⟩,
  ⟨934, 930, 2, 10, 74⟩,
  ⟨934, 932, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range934Keys : erdos1011PriceS10A5L5Range934Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range934Domain 934 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range934Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range934Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range934 {R J : Nat}
    (hR : 934 ≤ R ∧ R < 935) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range934Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range934Keys erdos1011PriceS10A5L5Range934Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range934
