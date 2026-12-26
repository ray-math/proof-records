import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange413Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange413Table : List Erdos1011PriceWitness := [
  ⟨413, 1, 6, 4, 44⟩,
  ⟨413, 4, 6, 4, 44⟩,
  ⟨413, 5, 6, 6, 70⟩,
  ⟨413, 8, 6, 6, 44⟩,
  ⟨413, 9, 6, 6, 70⟩,
  ⟨413, 16, 6, 6, 44⟩,
  ⟨413, 20, 6, 6, 70⟩,
  ⟨413, 128, 6, 6, 44⟩,
  ⟨413, 129, 6, 6, 70⟩,
  ⟨413, 132, 6, 6, 70⟩,
  ⟨413, 133, 6, 8, 86⟩,
  ⟨413, 136, 6, 8, 70⟩,
  ⟨413, 137, 5, 8, 86⟩,
  ⟨413, 144, 6, 8, 70⟩,
  ⟨413, 148, 5, 8, 86⟩,
  ⟨413, 256, 6, 6, 44⟩,
  ⟨413, 257, 6, 6, 70⟩,
  ⟨413, 260, 6, 6, 70⟩,
  ⟨413, 261, 6, 8, 86⟩,
  ⟨413, 264, 6, 8, 70⟩,
  ⟨413, 265, 5, 8, 86⟩,
  ⟨413, 272, 6, 8, 70⟩,
  ⟨413, 276, 5, 8, 86⟩,
  ⟨413, 384, 6, 8, 70⟩,
  ⟨413, 385, 4, 8, 86⟩,
  ⟨413, 388, 4, 8, 86⟩,
  ⟨413, 389, 4, 10, 94⟩,
  ⟨413, 392, 4, 10, 82⟩,
  ⟨413, 393, 4, 10, 88⟩,
  ⟨413, 400, 4, 10, 82⟩,
  ⟨413, 404, 4, 10, 88⟩,
  ⟨414, 2, 6, 4, 44⟩,
  ⟨414, 4, 6, 6, 44⟩,
  ⟨414, 8, 6, 6, 44⟩,
  ⟨414, 10, 6, 6, 70⟩,
  ⟨414, 16, 6, 4, 44⟩,
  ⟨414, 18, 6, 6, 70⟩,
  ⟨414, 20, 6, 6, 70⟩,
  ⟨414, 128, 6, 6, 44⟩,
  ⟨414, 130, 6, 6, 70⟩,
  ⟨414, 132, 6, 8, 70⟩,
  ⟨414, 136, 6, 8, 70⟩,
  ⟨414, 138, 5, 8, 86⟩,
  ⟨414, 144, 6, 6, 70⟩,
  ⟨414, 146, 6, 8, 86⟩,
  ⟨414, 148, 5, 8, 86⟩,
  ⟨414, 256, 6, 6, 44⟩,
  ⟨414, 258, 6, 6, 70⟩,
  ⟨414, 260, 6, 8, 70⟩,
  ⟨414, 264, 6, 8, 70⟩,
  ⟨414, 266, 5, 8, 86⟩,
  ⟨414, 272, 6, 6, 70⟩,
  ⟨414, 274, 6, 8, 86⟩,
  ⟨414, 276, 5, 8, 86⟩,
  ⟨414, 384, 6, 8, 70⟩,
  ⟨414, 386, 4, 8, 86⟩,
  ⟨414, 388, 4, 10, 82⟩,
  ⟨414, 392, 4, 10, 82⟩,
  ⟨414, 394, 4, 10, 88⟩,
  ⟨414, 400, 4, 8, 86⟩,
  ⟨414, 402, 4, 10, 94⟩,
  ⟨414, 404, 4, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange413Keys : erdos1011PriceS9A6L5EdgeRange413Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange413Domain 413 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange413Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange413Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange413 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 415) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange413Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange413Keys erdos1011PriceS9A6L5EdgeRange413Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange413
