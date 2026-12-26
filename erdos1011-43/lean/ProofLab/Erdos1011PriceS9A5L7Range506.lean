import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range506Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range506Table : List Erdos1011PriceWitness := [
  ⟨506, 2, 4, 0, 34⟩,
  ⟨506, 8, 4, 2, 36⟩,
  ⟨506, 10, 4, 2, 56⟩,
  ⟨506, 16, 4, 4, 36⟩,
  ⟨506, 18, 4, 4, 56⟩,
  ⟨506, 32, 4, 4, 36⟩,
  ⟨506, 34, 4, 4, 56⟩,
  ⟨506, 40, 4, 4, 58⟩,
  ⟨506, 42, 4, 4, 72⟩,
  ⟨506, 64, 4, 2, 36⟩,
  ⟨506, 66, 4, 2, 56⟩,
  ⟨506, 72, 4, 4, 56⟩,
  ⟨506, 74, 4, 4, 70⟩,
  ⟨506, 80, 4, 4, 58⟩,
  ⟨506, 82, 4, 4, 72⟩,
  ⟨506, 128, 4, 4, 36⟩,
  ⟨506, 130, 4, 4, 56⟩,
  ⟨506, 136, 4, 4, 58⟩,
  ⟨506, 138, 4, 4, 72⟩,
  ⟨506, 144, 4, 6, 58⟩,
  ⟨506, 146, 3, 6, 71⟩,
  ⟨506, 160, 4, 6, 58⟩,
  ⟨506, 162, 3, 6, 71⟩,
  ⟨506, 168, 3, 7, 72⟩,
  ⟨506, 170, 3, 7, 80⟩,
  ⟨506, 192, 4, 4, 58⟩,
  ⟨506, 194, 4, 4, 72⟩,
  ⟨506, 200, 4, 6, 72⟩,
  ⟨506, 202, 4, 6, 80⟩,
  ⟨506, 208, 3, 7, 72⟩,
  ⟨506, 210, 3, 7, 80⟩,
  ⟨506, 256, 4, 4, 36⟩,
  ⟨506, 258, 4, 4, 56⟩,
  ⟨506, 264, 4, 4, 58⟩,
  ⟨506, 266, 4, 4, 72⟩,
  ⟨506, 272, 4, 6, 58⟩,
  ⟨506, 274, 3, 6, 71⟩,
  ⟨506, 288, 4, 6, 58⟩,
  ⟨506, 290, 3, 6, 71⟩,
  ⟨506, 296, 3, 7, 72⟩,
  ⟨506, 298, 3, 7, 80⟩,
  ⟨506, 320, 4, 4, 58⟩,
  ⟨506, 322, 4, 4, 72⟩,
  ⟨506, 328, 4, 6, 72⟩,
  ⟨506, 330, 4, 6, 80⟩,
  ⟨506, 336, 3, 7, 72⟩,
  ⟨506, 338, 3, 7, 80⟩,
  ⟨506, 384, 3, 7, 57⟩,
  ⟨506, 386, 3, 6, 70⟩,
  ⟨506, 392, 2, 8, 68⟩,
  ⟨506, 394, 2, 8, 76⟩,
  ⟨506, 400, 2, 8, 64⟩,
  ⟨506, 402, 2, 8, 72⟩,
  ⟨506, 416, 2, 8, 64⟩,
  ⟨506, 418, 2, 8, 72⟩,
  ⟨506, 424, 2, 8, 72⟩,
  ⟨506, 426, 2, 8, 78⟩,
  ⟨506, 448, 2, 8, 68⟩,
  ⟨506, 450, 2, 8, 76⟩,
  ⟨506, 456, 2, 8, 72⟩,
  ⟨506, 458, 2, 8, 78⟩,
  ⟨506, 464, 2, 8, 72⟩,
  ⟨506, 466, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range506Keys : erdos1011PriceS9A5L7Range506Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range506Domain 506 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range506Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range506Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range506 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range506Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range506Keys erdos1011PriceS9A5L7Range506Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range506
