import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range819Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range819Table : List Erdos1011PriceWitness := [
  ⟨819, 1, 8, 6, 46⟩,
  ⟨819, 2, 6, 6, 48⟩,
  ⟨819, 16, 6, 6, 48⟩,
  ⟨819, 17, 6, 6, 74⟩,
  ⟨819, 18, 6, 8, 72⟩,
  ⟨819, 32, 8, 6, 46⟩,
  ⟨819, 33, 6, 6, 76⟩,
  ⟨819, 34, 6, 6, 74⟩,
  ⟨819, 256, 6, 8, 46⟩,
  ⟨819, 257, 6, 8, 72⟩,
  ⟨819, 258, 6, 8, 72⟩,
  ⟨819, 272, 6, 8, 72⟩,
  ⟨819, 273, 6, 8, 88⟩,
  ⟨819, 274, 6, 8, 88⟩,
  ⟨819, 288, 6, 8, 72⟩,
  ⟨819, 289, 6, 8, 90⟩,
  ⟨819, 290, 6, 8, 88⟩,
  ⟨819, 512, 6, 8, 46⟩,
  ⟨819, 513, 6, 8, 72⟩,
  ⟨819, 514, 6, 8, 72⟩,
  ⟨819, 528, 6, 8, 72⟩,
  ⟨819, 529, 6, 8, 88⟩,
  ⟨819, 530, 6, 8, 88⟩,
  ⟨819, 544, 6, 8, 72⟩,
  ⟨819, 545, 6, 8, 90⟩,
  ⟨819, 546, 6, 8, 88⟩,
  ⟨819, 768, 6, 8, 72⟩,
  ⟨819, 769, 6, 10, 88⟩,
  ⟨819, 770, 4, 10, 84⟩,
  ⟨819, 784, 4, 10, 84⟩,
  ⟨819, 785, 4, 10, 86⟩,
  ⟨819, 786, 4, 10, 80⟩,
  ⟨819, 800, 6, 10, 88⟩,
  ⟨819, 801, 4, 10, 92⟩,
  ⟨819, 802, 4, 10, 86⟩,
  ⟨820, 4, 8, 6, 42⟩,
  ⟨820, 16, 8, 6, 44⟩,
  ⟨820, 20, 8, 8, 68⟩,
  ⟨820, 32, 8, 8, 44⟩,
  ⟨820, 36, 8, 8, 68⟩,
  ⟨820, 256, 8, 8, 44⟩,
  ⟨820, 260, 8, 8, 68⟩,
  ⟨820, 272, 8, 8, 70⟩,
  ⟨820, 276, 8, 10, 80⟩,
  ⟨820, 288, 8, 10, 70⟩,
  ⟨820, 292, 8, 10, 80⟩,
  ⟨820, 512, 8, 8, 44⟩,
  ⟨820, 516, 8, 8, 68⟩,
  ⟨820, 528, 8, 8, 70⟩,
  ⟨820, 532, 8, 10, 80⟩,
  ⟨820, 544, 8, 10, 70⟩,
  ⟨820, 548, 8, 10, 80⟩,
  ⟨820, 768, 6, 10, 62⟩,
  ⟨820, 772, 6, 10, 72⟩,
  ⟨820, 784, 6, 10, 70⟩,
  ⟨820, 788, 6, 10, 68⟩,
  ⟨820, 800, 6, 10, 68⟩,
  ⟨820, 804, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L7Range819Keys : erdos1011PriceS10A5L7Range819Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range819Domain 819 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range819Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range819Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range819 {R J : Nat}
    (hR : 819 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range819Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range819Keys erdos1011PriceS10A5L7Range819Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range819
