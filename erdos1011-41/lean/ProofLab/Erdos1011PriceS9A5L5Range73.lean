import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range73Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 10, 8, 30⟩,
  ⟨73, 8, 10, 8, 30⟩,
  ⟨73, 9, 10, 10, 40⟩,
  ⟨73, 64, 8, 10, 30⟩,
  ⟨73, 65, 8, 10, 38⟩,
  ⟨73, 72, 8, 10, 38⟩,
  ⟨73, 73, 0, 10, 30⟩,
  ⟨74, 2, 10, 8, 30⟩,
  ⟨74, 8, 10, 8, 30⟩,
  ⟨74, 10, 10, 10, 40⟩,
  ⟨74, 64, 8, 10, 30⟩,
  ⟨74, 66, 8, 10, 38⟩,
  ⟨74, 72, 8, 10, 38⟩,
  ⟨74, 74, 0, 10, 30⟩,
  ⟨75, 1, 10, 8, 40⟩,
  ⟨75, 2, 10, 8, 40⟩,
  ⟨75, 8, 10, 6, 38⟩,
  ⟨75, 9, 10, 8, 60⟩,
  ⟨75, 10, 10, 8, 60⟩,
  ⟨75, 64, 8, 10, 38⟩,
  ⟨75, 65, 8, 10, 54⟩,
  ⟨75, 66, 8, 10, 54⟩,
  ⟨75, 72, 8, 10, 56⟩,
  ⟨75, 73, 8, 10, 56⟩,
  ⟨75, 74, 8, 10, 56⟩,
  ⟨76, 4, 10, 10, 30⟩,
  ⟨76, 8, 10, 10, 30⟩,
  ⟨76, 64, 10, 10, 30⟩,
  ⟨76, 68, 8, 10, 40⟩,
  ⟨76, 72, 8, 10, 40⟩,
  ⟨77, 1, 10, 6, 38⟩,
  ⟨77, 4, 10, 8, 40⟩,
  ⟨77, 5, 10, 8, 60⟩,
  ⟨77, 8, 10, 8, 40⟩,
  ⟨77, 9, 10, 8, 60⟩,
  ⟨77, 64, 8, 10, 38⟩,
  ⟨77, 65, 8, 10, 56⟩,
  ⟨77, 68, 8, 10, 54⟩,
  ⟨77, 69, 8, 10, 56⟩,
  ⟨77, 72, 8, 10, 54⟩,
  ⟨77, 73, 8, 10, 56⟩,
  ⟨78, 2, 10, 8, 40⟩,
  ⟨78, 4, 10, 10, 40⟩,
  ⟨78, 8, 10, 8, 40⟩,
  ⟨78, 10, 8, 10, 60⟩,
  ⟨78, 64, 10, 10, 40⟩,
  ⟨78, 66, 8, 10, 58⟩,
  ⟨78, 68, 8, 10, 56⟩,
  ⟨78, 72, 8, 10, 58⟩,
  ⟨78, 74, 8, 10, 58⟩,
  ⟨79, 1, 8, 6, 46⟩,
  ⟨79, 2, 8, 8, 46⟩,
  ⟨79, 4, 8, 8, 46⟩,
  ⟨79, 5, 8, 8, 72⟩,
  ⟨79, 8, 8, 6, 46⟩,
  ⟨79, 9, 8, 8, 72⟩,
  ⟨79, 10, 8, 8, 72⟩,
  ⟨79, 64, 8, 8, 46⟩,
  ⟨79, 65, 8, 8, 72⟩,
  ⟨79, 66, 8, 10, 70⟩,
  ⟨79, 68, 8, 10, 70⟩,
  ⟨79, 69, 6, 10, 80⟩,
  ⟨79, 72, 8, 8, 72⟩,
  ⟨79, 73, 8, 10, 82⟩,
  ⟨79, 74, 6, 10, 80⟩,
  ⟨80, 16, 10, 10, 20⟩,
  ⟨80, 64, 10, 10, 20⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 10, 10, 30⟩,
  ⟨81, 16, 10, 10, 30⟩,
  ⟨81, 64, 10, 10, 30⟩,
  ⟨81, 65, 8, 10, 40⟩,
  ⟨81, 80, 8, 10, 40⟩,
  ⟨82, 2, 10, 8, 30⟩,
  ⟨82, 16, 10, 8, 30⟩,
  ⟨82, 18, 10, 10, 40⟩,
  ⟨82, 64, 8, 10, 30⟩,
  ⟨82, 66, 8, 10, 38⟩,
  ⟨82, 80, 8, 10, 38⟩,
  ⟨82, 82, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L5Range73Keys : erdos1011PriceS9A5L5Range73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range73Domain 73 10 := by decide +kernel

theorem erdos1011PriceS9A5L5Range73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range73Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range73Keys erdos1011PriceS9A5L5Range73Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range73
