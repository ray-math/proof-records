import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange333Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange333Table : List Erdos1011PriceWitness := [
  ⟨333, 1, 8, 4, 42⟩,
  ⟨333, 4, 8, 6, 44⟩,
  ⟨333, 5, 8, 6, 68⟩,
  ⟨333, 8, 8, 6, 44⟩,
  ⟨333, 9, 8, 6, 68⟩,
  ⟨333, 64, 8, 8, 44⟩,
  ⟨333, 65, 8, 8, 68⟩,
  ⟨333, 68, 6, 8, 70⟩,
  ⟨333, 69, 6, 8, 80⟩,
  ⟨333, 72, 6, 8, 70⟩,
  ⟨333, 73, 6, 8, 80⟩,
  ⟨333, 256, 8, 8, 44⟩,
  ⟨333, 257, 8, 8, 68⟩,
  ⟨333, 260, 6, 8, 70⟩,
  ⟨333, 261, 6, 8, 80⟩,
  ⟨333, 264, 6, 8, 70⟩,
  ⟨333, 265, 6, 8, 80⟩,
  ⟨333, 320, 6, 10, 62⟩,
  ⟨333, 321, 6, 10, 72⟩,
  ⟨333, 324, 4, 10, 70⟩,
  ⟨333, 325, 4, 10, 72⟩,
  ⟨333, 328, 4, 10, 70⟩,
  ⟨333, 329, 4, 10, 72⟩,
  ⟨334, 2, 8, 6, 40⟩,
  ⟨334, 4, 8, 8, 40⟩,
  ⟨334, 8, 8, 6, 40⟩,
  ⟨334, 10, 6, 8, 64⟩,
  ⟨334, 64, 8, 8, 40⟩,
  ⟨334, 66, 6, 8, 64⟩,
  ⟨334, 68, 6, 8, 64⟩,
  ⟨334, 72, 6, 8, 64⟩,
  ⟨334, 74, 6, 8, 74⟩,
  ⟨334, 256, 8, 8, 40⟩,
  ⟨334, 258, 6, 8, 64⟩,
  ⟨334, 260, 6, 8, 64⟩,
  ⟨334, 264, 6, 8, 64⟩,
  ⟨334, 266, 6, 8, 74⟩,
  ⟨334, 320, 6, 8, 64⟩,
  ⟨334, 322, 6, 10, 74⟩,
  ⟨334, 324, 6, 10, 74⟩,
  ⟨334, 328, 6, 10, 74⟩,
  ⟨334, 330, 6, 10, 74⟩,
  ⟨335, 1, 6, 4, 44⟩,
  ⟨335, 2, 6, 6, 44⟩,
  ⟨335, 4, 6, 6, 44⟩,
  ⟨335, 5, 6, 6, 70⟩,
  ⟨335, 8, 6, 4, 44⟩,
  ⟨335, 9, 6, 6, 70⟩,
  ⟨335, 10, 6, 6, 70⟩,
  ⟨335, 64, 6, 6, 44⟩,
  ⟨335, 65, 6, 6, 70⟩,
  ⟨335, 66, 6, 8, 70⟩,
  ⟨335, 68, 6, 8, 70⟩,
  ⟨335, 69, 5, 8, 86⟩,
  ⟨335, 72, 6, 6, 70⟩,
  ⟨335, 73, 6, 8, 86⟩,
  ⟨335, 74, 5, 8, 86⟩,
  ⟨335, 256, 6, 6, 44⟩,
  ⟨335, 257, 6, 6, 70⟩,
  ⟨335, 258, 6, 8, 70⟩,
  ⟨335, 260, 6, 8, 70⟩,
  ⟨335, 261, 5, 8, 86⟩,
  ⟨335, 264, 6, 6, 70⟩,
  ⟨335, 265, 6, 8, 86⟩,
  ⟨335, 266, 5, 8, 86⟩,
  ⟨335, 320, 6, 8, 70⟩,
  ⟨335, 321, 4, 8, 86⟩,
  ⟨335, 322, 4, 10, 82⟩,
  ⟨335, 324, 4, 10, 82⟩,
  ⟨335, 325, 4, 10, 88⟩,
  ⟨335, 328, 4, 8, 86⟩,
  ⟨335, 329, 4, 10, 94⟩,
  ⟨335, 330, 4, 10, 88⟩,
  ⟨336, 16, 10, 8, 28⟩,
  ⟨336, 64, 10, 10, 30⟩,
  ⟨336, 80, 10, 10, 40⟩,
  ⟨336, 256, 10, 10, 30⟩,
  ⟨336, 272, 10, 10, 40⟩,
  ⟨336, 320, 6, 12, 40⟩,
  ⟨336, 336, 0, 12, 36⟩]

theorem erdos1011PriceS9A6L5EdgeRange333Keys : erdos1011PriceS9A6L5EdgeRange333Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange333Domain 333 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange333Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange333Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange333 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 337) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange333Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange333Keys erdos1011PriceS9A6L5EdgeRange333Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange333
