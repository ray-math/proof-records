import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange344Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange344Table : List Erdos1011PriceWitness := [
  ⟨344, 8, 8, 8, 36⟩,
  ⟨344, 16, 8, 8, 36⟩,
  ⟨344, 64, 8, 8, 36⟩,
  ⟨344, 72, 8, 10, 54⟩,
  ⟨344, 80, 8, 10, 54⟩,
  ⟨344, 256, 8, 8, 36⟩,
  ⟨344, 264, 8, 10, 54⟩,
  ⟨344, 272, 8, 10, 54⟩,
  ⟨344, 320, 6, 10, 54⟩,
  ⟨344, 328, 6, 10, 58⟩,
  ⟨344, 336, 6, 10, 58⟩,
  ⟨345, 1, 8, 6, 40⟩,
  ⟨345, 8, 8, 6, 40⟩,
  ⟨345, 9, 6, 8, 64⟩,
  ⟨345, 16, 8, 8, 40⟩,
  ⟨345, 64, 8, 8, 40⟩,
  ⟨345, 65, 6, 8, 64⟩,
  ⟨345, 72, 6, 8, 64⟩,
  ⟨345, 73, 6, 8, 74⟩,
  ⟨345, 80, 6, 8, 64⟩,
  ⟨345, 256, 8, 8, 40⟩,
  ⟨345, 257, 6, 8, 64⟩,
  ⟨345, 264, 6, 8, 64⟩,
  ⟨345, 265, 6, 8, 74⟩,
  ⟨345, 272, 6, 8, 64⟩,
  ⟨345, 320, 6, 8, 64⟩,
  ⟨345, 321, 6, 10, 74⟩,
  ⟨345, 328, 6, 10, 74⟩,
  ⟨345, 329, 6, 10, 74⟩,
  ⟨345, 336, 6, 10, 74⟩,
  ⟨346, 2, 8, 4, 42⟩,
  ⟨346, 8, 8, 6, 44⟩,
  ⟨346, 10, 8, 6, 68⟩,
  ⟨346, 16, 8, 6, 44⟩,
  ⟨346, 18, 8, 6, 68⟩,
  ⟨346, 64, 8, 8, 44⟩,
  ⟨346, 66, 8, 8, 68⟩,
  ⟨346, 72, 6, 8, 70⟩,
  ⟨346, 74, 6, 8, 80⟩,
  ⟨346, 80, 6, 8, 70⟩,
  ⟨346, 82, 6, 8, 80⟩,
  ⟨346, 256, 8, 8, 44⟩,
  ⟨346, 258, 8, 8, 68⟩,
  ⟨346, 264, 6, 8, 70⟩,
  ⟨346, 266, 6, 8, 80⟩,
  ⟨346, 272, 6, 8, 70⟩,
  ⟨346, 274, 6, 8, 80⟩,
  ⟨346, 320, 6, 10, 62⟩,
  ⟨346, 322, 6, 10, 72⟩,
  ⟨346, 328, 4, 10, 70⟩,
  ⟨346, 330, 4, 10, 72⟩,
  ⟨346, 336, 4, 10, 70⟩,
  ⟨346, 338, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange344Keys : erdos1011PriceS9A6L5EdgeRange344Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange344Domain 344 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange344Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange344Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange344 {R J : Nat}
    (hR : 344 ≤ R ∧ R < 347) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange344Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange344Keys erdos1011PriceS9A6L5EdgeRange344Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange344
