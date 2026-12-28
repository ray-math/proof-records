import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange233Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange233Table : List Erdos1011PriceWitness := [
  ⟨233, 1, 8, 4, 38⟩,
  ⟨233, 8, 8, 4, 38⟩,
  ⟨233, 9, 6, 6, 60⟩,
  ⟨233, 32, 6, 8, 40⟩,
  ⟨233, 33, 6, 8, 60⟩,
  ⟨233, 40, 6, 8, 60⟩,
  ⟨233, 41, 6, 8, 68⟩,
  ⟨233, 64, 6, 8, 40⟩,
  ⟨233, 65, 6, 8, 60⟩,
  ⟨233, 72, 6, 8, 60⟩,
  ⟨233, 73, 6, 8, 68⟩,
  ⟨233, 96, 6, 8, 60⟩,
  ⟨233, 97, 6, 8, 70⟩,
  ⟨233, 104, 6, 8, 70⟩,
  ⟨233, 105, 6, 10, 68⟩,
  ⟨233, 128, 6, 8, 40⟩,
  ⟨233, 129, 6, 8, 60⟩,
  ⟨233, 136, 6, 8, 60⟩,
  ⟨233, 137, 6, 8, 68⟩,
  ⟨233, 160, 6, 8, 60⟩,
  ⟨233, 161, 6, 8, 70⟩,
  ⟨233, 168, 6, 8, 70⟩,
  ⟨233, 169, 6, 10, 68⟩,
  ⟨233, 192, 6, 8, 60⟩,
  ⟨233, 193, 6, 8, 70⟩,
  ⟨233, 200, 6, 8, 70⟩,
  ⟨233, 201, 6, 10, 68⟩,
  ⟨233, 224, 3, 10, 62⟩,
  ⟨233, 225, 2, 10, 62⟩,
  ⟨233, 232, 2, 10, 62⟩,
  ⟨233, 233, 0, 10, 60⟩,
  ⟨234, 2, 8, 4, 38⟩,
  ⟨234, 8, 8, 4, 38⟩,
  ⟨234, 10, 6, 6, 60⟩,
  ⟨234, 32, 6, 8, 40⟩,
  ⟨234, 34, 6, 8, 60⟩,
  ⟨234, 40, 6, 8, 60⟩,
  ⟨234, 42, 6, 8, 68⟩,
  ⟨234, 64, 6, 8, 40⟩,
  ⟨234, 66, 6, 8, 60⟩,
  ⟨234, 72, 6, 8, 60⟩,
  ⟨234, 74, 6, 8, 68⟩,
  ⟨234, 96, 6, 8, 60⟩,
  ⟨234, 98, 6, 8, 70⟩,
  ⟨234, 104, 6, 8, 70⟩,
  ⟨234, 106, 6, 10, 68⟩,
  ⟨234, 128, 6, 8, 40⟩,
  ⟨234, 130, 6, 8, 60⟩,
  ⟨234, 136, 6, 8, 60⟩,
  ⟨234, 138, 6, 8, 68⟩,
  ⟨234, 160, 6, 8, 60⟩,
  ⟨234, 162, 6, 8, 70⟩,
  ⟨234, 168, 6, 8, 70⟩,
  ⟨234, 170, 6, 10, 68⟩,
  ⟨234, 192, 6, 8, 60⟩,
  ⟨234, 194, 6, 8, 70⟩,
  ⟨234, 200, 6, 8, 70⟩,
  ⟨234, 202, 6, 10, 68⟩,
  ⟨234, 224, 3, 10, 62⟩,
  ⟨234, 226, 2, 10, 62⟩,
  ⟨234, 232, 2, 10, 62⟩,
  ⟨234, 234, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange233Keys : erdos1011PriceS9A6L5EdgeRange233Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange233Domain 233 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange233Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange233Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange233 {R J : Nat}
    (hR : 233 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange233Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange233Keys erdos1011PriceS9A6L5EdgeRange233Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange233
