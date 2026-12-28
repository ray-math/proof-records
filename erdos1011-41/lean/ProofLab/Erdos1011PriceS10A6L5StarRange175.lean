import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange175Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 8, 6, 56⟩,
  ⟨175, 2, 8, 8, 56⟩,
  ⟨175, 4, 8, 8, 56⟩,
  ⟨175, 5, 8, 8, 90⟩,
  ⟨175, 8, 8, 6, 56⟩,
  ⟨175, 9, 8, 8, 90⟩,
  ⟨175, 10, 8, 8, 90⟩,
  ⟨175, 32, 8, 8, 56⟩,
  ⟨175, 33, 8, 8, 90⟩,
  ⟨175, 34, 8, 10, 90⟩,
  ⟨175, 36, 8, 10, 90⟩,
  ⟨175, 37, 8, 10, 110⟩,
  ⟨175, 40, 8, 8, 90⟩,
  ⟨175, 41, 8, 10, 110⟩,
  ⟨175, 42, 8, 10, 110⟩,
  ⟨175, 128, 8, 8, 56⟩,
  ⟨175, 129, 8, 8, 90⟩,
  ⟨175, 130, 8, 10, 90⟩,
  ⟨175, 132, 8, 10, 90⟩,
  ⟨175, 133, 8, 10, 110⟩,
  ⟨175, 136, 8, 8, 90⟩,
  ⟨175, 137, 8, 10, 110⟩,
  ⟨175, 138, 8, 10, 110⟩,
  ⟨175, 160, 8, 10, 90⟩,
  ⟨175, 161, 8, 10, 110⟩,
  ⟨175, 162, 6, 12, 106⟩,
  ⟨175, 164, 6, 12, 106⟩,
  ⟨175, 165, 6, 12, 110⟩,
  ⟨175, 168, 8, 10, 110⟩,
  ⟨175, 169, 8, 12, 116⟩,
  ⟨175, 170, 6, 12, 110⟩,
  ⟨176, 16, 10, 10, 42⟩,
  ⟨176, 32, 10, 12, 38⟩,
  ⟨176, 48, 10, 12, 50⟩,
  ⟨176, 128, 10, 12, 38⟩,
  ⟨176, 144, 10, 12, 50⟩,
  ⟨176, 160, 8, 12, 44⟩,
  ⟨176, 176, 0, 12, 36⟩,
  ⟨177, 1, 10, 10, 44⟩,
  ⟨177, 16, 10, 10, 44⟩,
  ⟨177, 32, 10, 10, 44⟩,
  ⟨177, 33, 10, 12, 66⟩,
  ⟨177, 48, 10, 12, 66⟩,
  ⟨177, 128, 10, 10, 44⟩,
  ⟨177, 129, 10, 12, 66⟩,
  ⟨177, 144, 10, 12, 66⟩,
  ⟨177, 160, 8, 12, 64⟩,
  ⟨177, 161, 8, 12, 64⟩,
  ⟨177, 176, 8, 12, 64⟩,
  ⟨178, 2, 10, 8, 48⟩,
  ⟨178, 16, 10, 8, 48⟩,
  ⟨178, 18, 10, 10, 68⟩,
  ⟨178, 32, 10, 12, 46⟩,
  ⟨178, 34, 10, 12, 68⟩,
  ⟨178, 48, 10, 12, 68⟩,
  ⟨178, 50, 10, 12, 70⟩,
  ⟨178, 128, 10, 12, 46⟩,
  ⟨178, 130, 10, 12, 68⟩,
  ⟨178, 144, 10, 12, 68⟩,
  ⟨178, 146, 10, 12, 70⟩,
  ⟨178, 160, 8, 12, 60⟩,
  ⟨178, 162, 8, 12, 62⟩,
  ⟨178, 176, 8, 12, 62⟩,
  ⟨178, 178, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange175Keys : erdos1011PriceS10A6L5StarRange175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange175Domain 175 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange175Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange175Keys erdos1011PriceS10A6L5StarRange175Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange175
