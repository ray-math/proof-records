import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range864Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range864Table : List Erdos1011PriceWitness := [
  ⟨864, 32, 8, 8, 36⟩,
  ⟨864, 64, 8, 8, 36⟩,
  ⟨864, 256, 8, 8, 36⟩,
  ⟨864, 288, 8, 10, 54⟩,
  ⟨864, 320, 8, 10, 54⟩,
  ⟨864, 512, 8, 8, 36⟩,
  ⟨864, 544, 8, 10, 54⟩,
  ⟨864, 576, 8, 10, 54⟩,
  ⟨864, 768, 8, 10, 52⟩,
  ⟨864, 800, 6, 10, 54⟩,
  ⟨864, 832, 6, 10, 54⟩,
  ⟨865, 1, 8, 6, 40⟩,
  ⟨865, 32, 8, 6, 40⟩,
  ⟨865, 33, 8, 8, 64⟩,
  ⟨865, 64, 8, 8, 40⟩,
  ⟨865, 256, 8, 8, 40⟩,
  ⟨865, 257, 8, 8, 66⟩,
  ⟨865, 288, 8, 8, 66⟩,
  ⟨865, 289, 6, 10, 78⟩,
  ⟨865, 320, 6, 10, 66⟩,
  ⟨865, 512, 8, 8, 40⟩,
  ⟨865, 513, 8, 8, 66⟩,
  ⟨865, 544, 8, 8, 66⟩,
  ⟨865, 545, 6, 10, 78⟩,
  ⟨865, 576, 6, 10, 66⟩,
  ⟨865, 768, 6, 10, 66⟩,
  ⟨865, 769, 6, 10, 74⟩,
  ⟨865, 800, 6, 10, 74⟩,
  ⟨865, 801, 6, 10, 70⟩,
  ⟨865, 832, 6, 10, 70⟩,
  ⟨866, 2, 8, 6, 42⟩,
  ⟨866, 32, 8, 8, 44⟩,
  ⟨866, 34, 8, 8, 68⟩,
  ⟨866, 64, 8, 6, 44⟩,
  ⟨866, 66, 8, 8, 68⟩,
  ⟨866, 256, 8, 8, 44⟩,
  ⟨866, 258, 8, 8, 68⟩,
  ⟨866, 288, 8, 10, 70⟩,
  ⟨866, 290, 8, 10, 80⟩,
  ⟨866, 320, 8, 8, 70⟩,
  ⟨866, 322, 8, 10, 80⟩,
  ⟨866, 512, 8, 8, 44⟩,
  ⟨866, 514, 8, 8, 68⟩,
  ⟨866, 544, 8, 10, 70⟩,
  ⟨866, 546, 8, 10, 80⟩,
  ⟨866, 576, 8, 8, 70⟩,
  ⟨866, 578, 8, 10, 80⟩,
  ⟨866, 768, 6, 10, 62⟩,
  ⟨866, 770, 6, 10, 72⟩,
  ⟨866, 800, 6, 10, 68⟩,
  ⟨866, 802, 6, 10, 66⟩,
  ⟨866, 832, 6, 10, 70⟩,
  ⟨866, 834, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L7Range864Keys : erdos1011PriceS10A5L7Range864Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range864Domain 864 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range864Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range864Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range864 {R J : Nat}
    (hR : 864 ≤ R ∧ R < 867) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range864Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range864Keys erdos1011PriceS10A5L7Range864Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range864
