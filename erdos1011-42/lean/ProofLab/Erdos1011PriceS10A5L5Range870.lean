import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range870Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range870Table : List Erdos1011PriceWitness := [
  ⟨870, 2, 6, 6, 44⟩,
  ⟨870, 4, 6, 6, 44⟩,
  ⟨870, 32, 6, 6, 44⟩,
  ⟨870, 34, 6, 8, 70⟩,
  ⟨870, 36, 6, 8, 70⟩,
  ⟨870, 64, 6, 6, 44⟩,
  ⟨870, 66, 6, 8, 70⟩,
  ⟨870, 68, 6, 8, 70⟩,
  ⟨870, 96, 6, 8, 70⟩,
  ⟨870, 98, 6, 8, 88⟩,
  ⟨870, 100, 6, 8, 88⟩,
  ⟨870, 256, 6, 6, 44⟩,
  ⟨870, 258, 6, 8, 70⟩,
  ⟨870, 260, 6, 8, 70⟩,
  ⟨870, 288, 6, 8, 70⟩,
  ⟨870, 290, 6, 8, 88⟩,
  ⟨870, 292, 6, 8, 88⟩,
  ⟨870, 320, 6, 8, 70⟩,
  ⟨870, 322, 6, 8, 88⟩,
  ⟨870, 324, 6, 8, 88⟩,
  ⟨870, 352, 4, 10, 86⟩,
  ⟨870, 354, 4, 10, 88⟩,
  ⟨870, 356, 4, 10, 88⟩,
  ⟨870, 512, 6, 6, 44⟩,
  ⟨870, 514, 6, 8, 70⟩,
  ⟨870, 516, 6, 8, 70⟩,
  ⟨870, 544, 6, 8, 70⟩,
  ⟨870, 546, 6, 8, 88⟩,
  ⟨870, 548, 6, 8, 88⟩,
  ⟨870, 576, 6, 8, 70⟩,
  ⟨870, 578, 6, 8, 88⟩,
  ⟨870, 580, 6, 8, 88⟩,
  ⟨870, 608, 4, 10, 86⟩,
  ⟨870, 610, 4, 10, 88⟩,
  ⟨870, 612, 4, 10, 88⟩,
  ⟨870, 768, 6, 8, 70⟩,
  ⟨870, 770, 6, 8, 88⟩,
  ⟨870, 772, 6, 8, 88⟩,
  ⟨870, 800, 4, 10, 86⟩,
  ⟨870, 802, 4, 10, 88⟩,
  ⟨870, 804, 4, 10, 88⟩,
  ⟨870, 832, 4, 10, 86⟩,
  ⟨870, 834, 4, 10, 88⟩,
  ⟨870, 836, 4, 10, 88⟩,
  ⟨870, 864, 4, 10, 80⟩,
  ⟨870, 866, 2, 10, 74⟩,
  ⟨870, 868, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range870Keys : erdos1011PriceS10A5L5Range870Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range870Domain 870 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range870Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range870Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range870 {R J : Nat}
    (hR : 870 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range870Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range870Keys erdos1011PriceS10A5L5Range870Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range870
