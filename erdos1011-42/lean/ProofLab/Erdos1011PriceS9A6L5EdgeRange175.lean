import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange175Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 6, 4, 44⟩,
  ⟨175, 2, 6, 6, 44⟩,
  ⟨175, 4, 6, 6, 44⟩,
  ⟨175, 5, 6, 6, 70⟩,
  ⟨175, 8, 6, 4, 44⟩,
  ⟨175, 9, 6, 6, 70⟩,
  ⟨175, 10, 6, 6, 70⟩,
  ⟨175, 32, 6, 6, 44⟩,
  ⟨175, 33, 6, 6, 70⟩,
  ⟨175, 34, 6, 8, 70⟩,
  ⟨175, 36, 6, 8, 70⟩,
  ⟨175, 37, 5, 8, 86⟩,
  ⟨175, 40, 6, 6, 70⟩,
  ⟨175, 41, 6, 8, 86⟩,
  ⟨175, 42, 5, 8, 86⟩,
  ⟨175, 128, 6, 6, 44⟩,
  ⟨175, 129, 6, 6, 70⟩,
  ⟨175, 130, 6, 8, 70⟩,
  ⟨175, 132, 6, 8, 70⟩,
  ⟨175, 133, 5, 8, 86⟩,
  ⟨175, 136, 6, 6, 70⟩,
  ⟨175, 137, 6, 8, 86⟩,
  ⟨175, 138, 5, 8, 86⟩,
  ⟨175, 160, 6, 8, 70⟩,
  ⟨175, 161, 4, 8, 86⟩,
  ⟨175, 162, 4, 10, 82⟩,
  ⟨175, 164, 4, 10, 82⟩,
  ⟨175, 165, 4, 10, 88⟩,
  ⟨175, 168, 4, 8, 86⟩,
  ⟨175, 169, 4, 10, 94⟩,
  ⟨175, 170, 4, 10, 88⟩,
  ⟨176, 16, 10, 8, 28⟩,
  ⟨176, 32, 10, 10, 30⟩,
  ⟨176, 48, 10, 10, 40⟩,
  ⟨176, 128, 10, 10, 30⟩,
  ⟨176, 144, 10, 10, 40⟩,
  ⟨176, 160, 6, 12, 40⟩,
  ⟨176, 176, 0, 12, 36⟩,
  ⟨177, 1, 8, 8, 36⟩,
  ⟨177, 16, 8, 8, 36⟩,
  ⟨177, 32, 8, 8, 36⟩,
  ⟨177, 33, 8, 10, 54⟩,
  ⟨177, 48, 8, 10, 54⟩,
  ⟨177, 128, 8, 8, 36⟩,
  ⟨177, 129, 8, 10, 54⟩,
  ⟨177, 144, 8, 10, 54⟩,
  ⟨177, 160, 6, 10, 54⟩,
  ⟨177, 161, 6, 10, 58⟩,
  ⟨177, 176, 6, 10, 58⟩,
  ⟨178, 2, 10, 6, 38⟩,
  ⟨178, 16, 10, 6, 38⟩,
  ⟨178, 18, 8, 8, 56⟩,
  ⟨178, 32, 8, 10, 38⟩,
  ⟨178, 34, 8, 10, 56⟩,
  ⟨178, 48, 8, 10, 56⟩,
  ⟨178, 50, 8, 10, 58⟩,
  ⟨178, 128, 8, 10, 38⟩,
  ⟨178, 130, 8, 10, 56⟩,
  ⟨178, 144, 8, 10, 56⟩,
  ⟨178, 146, 8, 10, 58⟩,
  ⟨178, 160, 6, 10, 52⟩,
  ⟨178, 162, 6, 10, 56⟩,
  ⟨178, 176, 6, 10, 56⟩,
  ⟨178, 178, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange175Keys : erdos1011PriceS9A6L5EdgeRange175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange175Domain 175 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange175Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange175Keys erdos1011PriceS9A6L5EdgeRange175Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange175
