import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range224Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range224Table : List Erdos1011PriceWitness := [
  ⟨224, 32, 10, 10, 30⟩,
  ⟨224, 64, 10, 10, 30⟩,
  ⟨224, 96, 10, 10, 40⟩,
  ⟨224, 128, 10, 10, 30⟩,
  ⟨224, 160, 10, 10, 40⟩,
  ⟨224, 192, 10, 10, 40⟩,
  ⟨224, 224, 0, 10, 30⟩,
  ⟨225, 1, 10, 8, 38⟩,
  ⟨225, 32, 10, 10, 40⟩,
  ⟨225, 33, 10, 10, 60⟩,
  ⟨225, 64, 10, 10, 40⟩,
  ⟨225, 65, 10, 10, 60⟩,
  ⟨225, 96, 8, 10, 58⟩,
  ⟨225, 97, 8, 10, 60⟩,
  ⟨225, 128, 10, 10, 40⟩,
  ⟨225, 129, 10, 10, 60⟩,
  ⟨225, 160, 8, 10, 58⟩,
  ⟨225, 161, 8, 10, 60⟩,
  ⟨225, 192, 8, 10, 58⟩,
  ⟨225, 193, 8, 10, 60⟩,
  ⟨225, 224, 6, 10, 52⟩,
  ⟨225, 225, 0, 10, 40⟩,
  ⟨226, 2, 10, 8, 38⟩,
  ⟨226, 32, 10, 10, 40⟩,
  ⟨226, 34, 10, 10, 60⟩,
  ⟨226, 64, 10, 10, 40⟩,
  ⟨226, 66, 10, 10, 60⟩,
  ⟨226, 96, 8, 10, 58⟩,
  ⟨226, 98, 8, 10, 60⟩,
  ⟨226, 128, 10, 10, 40⟩,
  ⟨226, 130, 10, 10, 60⟩,
  ⟨226, 160, 8, 10, 58⟩,
  ⟨226, 162, 8, 10, 60⟩,
  ⟨226, 192, 8, 10, 58⟩,
  ⟨226, 194, 8, 10, 60⟩,
  ⟨226, 224, 6, 10, 52⟩,
  ⟨226, 226, 0, 10, 40⟩,
  ⟨227, 1, 8, 8, 46⟩,
  ⟨227, 2, 8, 8, 46⟩,
  ⟨227, 32, 8, 8, 46⟩,
  ⟨227, 33, 8, 10, 72⟩,
  ⟨227, 34, 8, 10, 72⟩,
  ⟨227, 64, 8, 8, 46⟩,
  ⟨227, 65, 8, 10, 72⟩,
  ⟨227, 66, 8, 10, 72⟩,
  ⟨227, 96, 8, 10, 70⟩,
  ⟨227, 97, 8, 10, 80⟩,
  ⟨227, 98, 8, 10, 80⟩,
  ⟨227, 128, 8, 8, 46⟩,
  ⟨227, 129, 8, 10, 72⟩,
  ⟨227, 130, 8, 10, 72⟩,
  ⟨227, 160, 8, 10, 70⟩,
  ⟨227, 161, 8, 10, 80⟩,
  ⟨227, 162, 8, 10, 80⟩,
  ⟨227, 192, 8, 10, 70⟩,
  ⟨227, 193, 8, 10, 80⟩,
  ⟨227, 194, 8, 10, 80⟩,
  ⟨227, 224, 6, 10, 74⟩,
  ⟨227, 225, 6, 10, 68⟩,
  ⟨227, 226, 6, 10, 68⟩,
  ⟨228, 4, 10, 8, 38⟩,
  ⟨228, 32, 10, 10, 40⟩,
  ⟨228, 36, 10, 10, 60⟩,
  ⟨228, 64, 10, 10, 40⟩,
  ⟨228, 68, 10, 10, 60⟩,
  ⟨228, 96, 8, 10, 58⟩,
  ⟨228, 100, 8, 10, 60⟩,
  ⟨228, 128, 10, 10, 40⟩,
  ⟨228, 132, 10, 10, 60⟩,
  ⟨228, 160, 8, 10, 58⟩,
  ⟨228, 164, 8, 10, 60⟩,
  ⟨228, 192, 8, 10, 58⟩,
  ⟨228, 196, 8, 10, 60⟩,
  ⟨228, 224, 6, 10, 52⟩,
  ⟨228, 228, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range224Keys : erdos1011PriceS10A5L5Range224Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range224Domain 224 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range224Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range224Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range224 {R J : Nat}
    (hR : 224 ≤ R ∧ R < 229) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range224Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range224Keys erdos1011PriceS10A5L5Range224Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range224
