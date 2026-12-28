import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange189Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 6, 4, 44⟩,
  ⟨189, 4, 6, 4, 44⟩,
  ⟨189, 5, 6, 6, 70⟩,
  ⟨189, 8, 6, 6, 44⟩,
  ⟨189, 9, 6, 6, 70⟩,
  ⟨189, 16, 6, 6, 44⟩,
  ⟨189, 20, 6, 6, 70⟩,
  ⟨189, 32, 6, 6, 44⟩,
  ⟨189, 33, 6, 6, 70⟩,
  ⟨189, 36, 6, 6, 70⟩,
  ⟨189, 37, 6, 8, 86⟩,
  ⟨189, 40, 6, 8, 70⟩,
  ⟨189, 41, 5, 8, 86⟩,
  ⟨189, 48, 6, 8, 70⟩,
  ⟨189, 52, 5, 8, 86⟩,
  ⟨189, 128, 6, 6, 44⟩,
  ⟨189, 129, 6, 6, 70⟩,
  ⟨189, 132, 6, 6, 70⟩,
  ⟨189, 133, 6, 8, 86⟩,
  ⟨189, 136, 6, 8, 70⟩,
  ⟨189, 137, 5, 8, 86⟩,
  ⟨189, 144, 6, 8, 70⟩,
  ⟨189, 148, 5, 8, 86⟩,
  ⟨189, 160, 6, 8, 70⟩,
  ⟨189, 161, 4, 8, 86⟩,
  ⟨189, 164, 4, 8, 86⟩,
  ⟨189, 165, 4, 10, 94⟩,
  ⟨189, 168, 4, 10, 82⟩,
  ⟨189, 169, 4, 10, 88⟩,
  ⟨189, 176, 4, 10, 82⟩,
  ⟨189, 180, 4, 10, 88⟩,
  ⟨190, 2, 6, 4, 44⟩,
  ⟨190, 4, 6, 6, 44⟩,
  ⟨190, 8, 6, 6, 44⟩,
  ⟨190, 10, 6, 6, 70⟩,
  ⟨190, 16, 6, 4, 44⟩,
  ⟨190, 18, 6, 6, 70⟩,
  ⟨190, 20, 6, 6, 70⟩,
  ⟨190, 32, 6, 6, 44⟩,
  ⟨190, 34, 6, 6, 70⟩,
  ⟨190, 36, 6, 8, 70⟩,
  ⟨190, 40, 6, 8, 70⟩,
  ⟨190, 42, 5, 8, 86⟩,
  ⟨190, 48, 6, 6, 70⟩,
  ⟨190, 50, 6, 8, 86⟩,
  ⟨190, 52, 5, 8, 86⟩,
  ⟨190, 128, 6, 6, 44⟩,
  ⟨190, 130, 6, 6, 70⟩,
  ⟨190, 132, 6, 8, 70⟩,
  ⟨190, 136, 6, 8, 70⟩,
  ⟨190, 138, 5, 8, 86⟩,
  ⟨190, 144, 6, 6, 70⟩,
  ⟨190, 146, 6, 8, 86⟩,
  ⟨190, 148, 5, 8, 86⟩,
  ⟨190, 160, 6, 8, 70⟩,
  ⟨190, 162, 4, 8, 86⟩,
  ⟨190, 164, 4, 10, 82⟩,
  ⟨190, 168, 4, 10, 82⟩,
  ⟨190, 170, 4, 10, 88⟩,
  ⟨190, 176, 4, 8, 86⟩,
  ⟨190, 178, 4, 10, 94⟩,
  ⟨190, 180, 4, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange189Keys : erdos1011PriceS9A6L5EdgeRange189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange189Domain 189 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange189Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange189Keys erdos1011PriceS9A6L5EdgeRange189Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange189
