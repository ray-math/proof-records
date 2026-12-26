import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range75Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 10, 10, 40⟩,
  ⟨75, 2, 10, 10, 40⟩,
  ⟨75, 8, 10, 8, 40⟩,
  ⟨75, 9, 10, 10, 60⟩,
  ⟨75, 10, 10, 10, 60⟩,
  ⟨75, 64, 10, 10, 40⟩,
  ⟨75, 66, 10, 10, 60⟩,
  ⟨75, 72, 10, 10, 60⟩,
  ⟨75, 74, 10, 10, 60⟩,
  ⟨76, 4, 10, 10, 30⟩,
  ⟨76, 8, 10, 10, 30⟩,
  ⟨76, 64, 10, 10, 30⟩,
  ⟨76, 68, 10, 10, 40⟩,
  ⟨76, 72, 10, 10, 40⟩,
  ⟨77, 1, 10, 10, 40⟩,
  ⟨77, 4, 10, 10, 40⟩,
  ⟨77, 5, 10, 10, 60⟩,
  ⟨77, 8, 10, 10, 40⟩,
  ⟨77, 9, 10, 10, 60⟩,
  ⟨77, 64, 10, 10, 40⟩,
  ⟨77, 68, 10, 10, 60⟩,
  ⟨77, 72, 8, 10, 60⟩,
  ⟨78, 2, 10, 10, 40⟩,
  ⟨78, 4, 10, 10, 40⟩,
  ⟨78, 8, 10, 10, 40⟩,
  ⟨78, 10, 10, 10, 60⟩,
  ⟨78, 64, 10, 8, 40⟩,
  ⟨78, 66, 10, 10, 60⟩,
  ⟨78, 68, 10, 10, 60⟩,
  ⟨78, 72, 10, 10, 60⟩,
  ⟨78, 74, 10, 10, 60⟩,
  ⟨79, 1, 10, 10, 50⟩,
  ⟨79, 2, 10, 10, 50⟩,
  ⟨79, 4, 10, 10, 50⟩,
  ⟨79, 5, 8, 10, 76⟩,
  ⟨79, 8, 10, 8, 50⟩,
  ⟨79, 9, 8, 10, 78⟩,
  ⟨79, 10, 8, 10, 78⟩,
  ⟨79, 64, 10, 8, 50⟩,
  ⟨79, 66, 8, 10, 78⟩,
  ⟨79, 68, 8, 10, 78⟩,
  ⟨79, 72, 8, 10, 80⟩,
  ⟨79, 74, 8, 10, 86⟩,
  ⟨80, 16, 10, 10, 20⟩,
  ⟨80, 64, 10, 10, 20⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 10, 10, 30⟩,
  ⟨81, 16, 10, 10, 30⟩,
  ⟨81, 17, 10, 10, 40⟩,
  ⟨81, 64, 10, 10, 30⟩,
  ⟨81, 80, 10, 10, 40⟩,
  ⟨82, 2, 10, 10, 30⟩,
  ⟨82, 16, 10, 10, 30⟩,
  ⟨82, 18, 8, 10, 40⟩,
  ⟨82, 64, 10, 10, 30⟩,
  ⟨82, 66, 10, 10, 40⟩,
  ⟨82, 80, 10, 10, 40⟩,
  ⟨82, 82, 0, 10, 30⟩,
  ⟨83, 1, 10, 10, 40⟩,
  ⟨83, 2, 10, 10, 40⟩,
  ⟨83, 16, 10, 8, 40⟩,
  ⟨83, 17, 10, 10, 60⟩,
  ⟨83, 18, 10, 10, 60⟩,
  ⟨83, 64, 10, 10, 40⟩,
  ⟨83, 66, 10, 10, 60⟩,
  ⟨83, 80, 10, 10, 60⟩,
  ⟨83, 82, 10, 10, 60⟩,
  ⟨84, 4, 10, 10, 30⟩,
  ⟨84, 16, 10, 10, 30⟩,
  ⟨84, 20, 10, 10, 40⟩,
  ⟨84, 64, 10, 10, 30⟩,
  ⟨84, 68, 8, 10, 40⟩,
  ⟨84, 80, 10, 10, 40⟩,
  ⟨84, 84, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range75Keys : erdos1011PriceS10A5L7Range75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range75Domain 75 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range75Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 85) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range75Keys erdos1011PriceS10A5L7Range75Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range75
