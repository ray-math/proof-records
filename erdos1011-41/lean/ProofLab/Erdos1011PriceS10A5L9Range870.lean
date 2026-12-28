import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range870Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range870Table : List Erdos1011PriceWitness := [
  ⟨870, 2, 6, 6, 44⟩,
  ⟨870, 4, 6, 6, 44⟩,
  ⟨870, 32, 6, 6, 44⟩,
  ⟨870, 34, 6, 6, 70⟩,
  ⟨870, 36, 6, 8, 68⟩,
  ⟨870, 64, 6, 6, 44⟩,
  ⟨870, 66, 6, 6, 68⟩,
  ⟨870, 68, 6, 6, 70⟩,
  ⟨870, 256, 6, 4, 42⟩,
  ⟨870, 258, 6, 6, 68⟩,
  ⟨870, 260, 6, 6, 68⟩,
  ⟨870, 288, 6, 6, 68⟩,
  ⟨870, 290, 6, 6, 84⟩,
  ⟨870, 292, 6, 6, 82⟩,
  ⟨870, 320, 6, 6, 68⟩,
  ⟨870, 322, 6, 6, 84⟩,
  ⟨870, 324, 6, 6, 84⟩,
  ⟨870, 512, 6, 8, 42⟩,
  ⟨870, 514, 6, 8, 68⟩,
  ⟨870, 516, 4, 8, 68⟩,
  ⟨870, 544, 4, 8, 68⟩,
  ⟨870, 546, 4, 8, 78⟩,
  ⟨870, 548, 4, 8, 74⟩,
  ⟨870, 576, 6, 8, 68⟩,
  ⟨870, 578, 4, 8, 80⟩,
  ⟨870, 580, 4, 8, 78⟩,
  ⟨870, 768, 6, 6, 68⟩,
  ⟨870, 770, 6, 8, 82⟩,
  ⟨870, 772, 4, 8, 80⟩,
  ⟨870, 800, 4, 8, 80⟩,
  ⟨870, 802, 4, 8, 84⟩,
  ⟨870, 804, 4, 8, 78⟩,
  ⟨870, 832, 6, 8, 82⟩,
  ⟨870, 834, 4, 8, 88⟩,
  ⟨870, 836, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range870Keys : erdos1011PriceS10A5L9Range870Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range870Domain 870 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range870Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range870Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range870 {R J : Nat}
    (hR : 870 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range870Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range870Keys erdos1011PriceS10A5L9Range870Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range870
