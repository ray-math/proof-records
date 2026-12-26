import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange75Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 10, 12, 44⟩,
  ⟨75, 2, 10, 10, 46⟩,
  ⟨75, 8, 10, 8, 46⟩,
  ⟨75, 9, 10, 12, 66⟩,
  ⟨75, 10, 10, 10, 68⟩,
  ⟨75, 64, 10, 10, 46⟩,
  ⟨75, 66, 10, 10, 68⟩,
  ⟨75, 72, 10, 10, 66⟩,
  ⟨75, 74, 10, 12, 70⟩,
  ⟨76, 4, 10, 12, 38⟩,
  ⟨76, 8, 10, 12, 38⟩,
  ⟨76, 64, 10, 10, 40⟩,
  ⟨76, 68, 10, 12, 48⟩,
  ⟨76, 72, 10, 12, 48⟩,
  ⟨77, 1, 10, 10, 44⟩,
  ⟨77, 4, 10, 10, 44⟩,
  ⟨77, 5, 10, 10, 68⟩,
  ⟨77, 8, 10, 10, 44⟩,
  ⟨77, 9, 10, 10, 66⟩,
  ⟨77, 64, 10, 10, 44⟩,
  ⟨77, 68, 10, 10, 66⟩,
  ⟨77, 72, 8, 12, 64⟩,
  ⟨78, 2, 10, 10, 46⟩,
  ⟨78, 4, 10, 12, 44⟩,
  ⟨78, 8, 10, 10, 46⟩,
  ⟨78, 10, 10, 10, 68⟩,
  ⟨78, 64, 10, 8, 46⟩,
  ⟨78, 66, 10, 10, 68⟩,
  ⟨78, 68, 10, 12, 66⟩,
  ⟨78, 72, 10, 10, 66⟩,
  ⟨78, 74, 10, 12, 70⟩,
  ⟨79, 1, 10, 10, 50⟩,
  ⟨79, 2, 10, 10, 50⟩,
  ⟨79, 4, 10, 10, 50⟩,
  ⟨79, 5, 8, 10, 80⟩,
  ⟨79, 8, 10, 8, 50⟩,
  ⟨79, 9, 8, 10, 80⟩,
  ⟨79, 10, 8, 10, 80⟩,
  ⟨79, 64, 10, 8, 50⟩,
  ⟨79, 66, 8, 10, 80⟩,
  ⟨79, 68, 8, 10, 80⟩,
  ⟨79, 72, 8, 10, 80⟩,
  ⟨79, 74, 8, 10, 92⟩,
  ⟨80, 16, 10, 10, 24⟩,
  ⟨80, 64, 10, 10, 24⟩,
  ⟨80, 80, 0, 12, 24⟩,
  ⟨81, 1, 10, 12, 34⟩,
  ⟨81, 16, 10, 10, 36⟩,
  ⟨81, 17, 10, 12, 46⟩,
  ⟨81, 64, 10, 10, 36⟩,
  ⟨81, 80, 10, 12, 48⟩,
  ⟨82, 2, 10, 10, 34⟩,
  ⟨82, 16, 10, 10, 34⟩,
  ⟨82, 18, 8, 10, 44⟩,
  ⟨82, 64, 10, 10, 34⟩,
  ⟨82, 66, 10, 10, 46⟩,
  ⟨82, 80, 10, 10, 46⟩,
  ⟨82, 82, 0, 12, 36⟩,
  ⟨83, 1, 10, 12, 44⟩,
  ⟨83, 2, 10, 10, 46⟩,
  ⟨83, 16, 10, 8, 46⟩,
  ⟨83, 17, 10, 12, 66⟩,
  ⟨83, 18, 10, 10, 66⟩,
  ⟨83, 64, 10, 10, 46⟩,
  ⟨83, 66, 10, 10, 68⟩,
  ⟨83, 80, 10, 10, 68⟩,
  ⟨83, 82, 10, 12, 70⟩,
  ⟨84, 4, 10, 10, 34⟩,
  ⟨84, 16, 10, 10, 34⟩,
  ⟨84, 20, 10, 10, 46⟩,
  ⟨84, 64, 10, 10, 34⟩,
  ⟨84, 68, 8, 10, 44⟩,
  ⟨84, 80, 10, 10, 46⟩,
  ⟨84, 84, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange75Keys : erdos1011PriceS10A6L7EdgeRange75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange75Domain 75 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange75Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 85) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange75Keys erdos1011PriceS10A6L7EdgeRange75Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange75
