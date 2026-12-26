import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range75Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 8, 10, 36⟩,
  ⟨75, 2, 8, 8, 38⟩,
  ⟨75, 8, 8, 6, 38⟩,
  ⟨75, 9, 8, 10, 54⟩,
  ⟨75, 10, 8, 8, 56⟩,
  ⟨75, 64, 8, 8, 38⟩,
  ⟨75, 66, 8, 8, 56⟩,
  ⟨75, 72, 8, 8, 54⟩,
  ⟨75, 74, 8, 10, 58⟩,
  ⟨76, 4, 10, 10, 30⟩,
  ⟨76, 8, 10, 10, 30⟩,
  ⟨76, 64, 10, 8, 30⟩,
  ⟨76, 68, 8, 10, 40⟩,
  ⟨76, 72, 8, 10, 40⟩,
  ⟨77, 1, 8, 8, 36⟩,
  ⟨77, 4, 8, 8, 36⟩,
  ⟨77, 5, 8, 8, 56⟩,
  ⟨77, 8, 8, 8, 36⟩,
  ⟨77, 9, 8, 8, 54⟩,
  ⟨77, 64, 8, 8, 36⟩,
  ⟨77, 68, 8, 8, 54⟩,
  ⟨77, 72, 6, 10, 52⟩,
  ⟨78, 2, 8, 8, 38⟩,
  ⟨78, 4, 8, 10, 36⟩,
  ⟨78, 8, 8, 8, 38⟩,
  ⟨78, 10, 8, 8, 56⟩,
  ⟨78, 64, 8, 6, 38⟩,
  ⟨78, 66, 8, 8, 56⟩,
  ⟨78, 68, 8, 10, 54⟩,
  ⟨78, 72, 8, 8, 54⟩,
  ⟨78, 74, 8, 10, 58⟩,
  ⟨79, 1, 8, 8, 40⟩,
  ⟨79, 2, 8, 8, 40⟩,
  ⟨79, 4, 8, 8, 40⟩,
  ⟨79, 5, 6, 8, 64⟩,
  ⟨79, 8, 8, 6, 40⟩,
  ⟨79, 9, 6, 8, 64⟩,
  ⟨79, 10, 6, 8, 64⟩,
  ⟨79, 64, 8, 6, 40⟩,
  ⟨79, 66, 6, 8, 64⟩,
  ⟨79, 68, 6, 8, 64⟩,
  ⟨79, 72, 6, 8, 64⟩,
  ⟨79, 74, 6, 8, 74⟩,
  ⟨80, 16, 8, 8, 20⟩,
  ⟨80, 64, 8, 8, 20⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 8, 10, 28⟩,
  ⟨81, 16, 10, 8, 28⟩,
  ⟨81, 17, 8, 10, 38⟩,
  ⟨81, 64, 8, 8, 30⟩,
  ⟨81, 80, 8, 10, 40⟩,
  ⟨82, 2, 8, 8, 28⟩,
  ⟨82, 16, 8, 8, 28⟩,
  ⟨82, 18, 6, 8, 36⟩,
  ⟨82, 64, 8, 8, 28⟩,
  ⟨82, 66, 8, 8, 38⟩,
  ⟨82, 80, 8, 8, 38⟩,
  ⟨82, 82, 0, 10, 30⟩,
  ⟨83, 1, 8, 10, 36⟩,
  ⟨83, 2, 8, 8, 38⟩,
  ⟨83, 16, 8, 6, 38⟩,
  ⟨83, 17, 8, 10, 54⟩,
  ⟨83, 18, 8, 8, 54⟩,
  ⟨83, 64, 8, 8, 38⟩,
  ⟨83, 66, 8, 8, 56⟩,
  ⟨83, 80, 8, 8, 56⟩,
  ⟨83, 82, 8, 10, 58⟩,
  ⟨84, 4, 8, 8, 28⟩,
  ⟨84, 16, 8, 8, 28⟩,
  ⟨84, 20, 8, 8, 38⟩,
  ⟨84, 64, 8, 8, 28⟩,
  ⟨84, 68, 6, 8, 36⟩,
  ⟨84, 80, 8, 8, 38⟩,
  ⟨84, 84, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range75Keys : erdos1011PriceS9A5L7Range75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range75Domain 75 10 := by decide +kernel

theorem erdos1011PriceS9A5L7Range75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range75Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 85) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range75Keys erdos1011PriceS9A5L7Range75Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range75
