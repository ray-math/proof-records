import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange506J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 426))
def erdos1011PriceS9A6L5EdgeRange506J0Table : List Erdos1011PriceWitness := [
  ⟨506, 2, 4, 0, 34⟩,
  ⟨506, 8, 4, 2, 36⟩,
  ⟨506, 10, 4, 2, 56⟩,
  ⟨506, 16, 4, 2, 36⟩,
  ⟨506, 18, 4, 2, 56⟩,
  ⟨506, 32, 4, 4, 36⟩,
  ⟨506, 34, 4, 4, 56⟩,
  ⟨506, 40, 4, 4, 58⟩,
  ⟨506, 42, 4, 4, 72⟩,
  ⟨506, 48, 4, 4, 58⟩,
  ⟨506, 50, 4, 4, 72⟩,
  ⟨506, 64, 4, 4, 36⟩,
  ⟨506, 66, 4, 4, 56⟩,
  ⟨506, 72, 4, 4, 58⟩,
  ⟨506, 74, 4, 4, 72⟩,
  ⟨506, 80, 4, 4, 58⟩,
  ⟨506, 82, 4, 4, 72⟩,
  ⟨506, 96, 4, 6, 58⟩,
  ⟨506, 98, 3, 6, 72⟩,
  ⟨506, 104, 3, 7, 72⟩,
  ⟨506, 106, 3, 7, 80⟩,
  ⟨506, 112, 3, 7, 72⟩,
  ⟨506, 114, 3, 7, 80⟩,
  ⟨506, 128, 4, 4, 36⟩,
  ⟨506, 130, 4, 4, 56⟩,
  ⟨506, 136, 4, 4, 58⟩,
  ⟨506, 138, 4, 4, 72⟩,
  ⟨506, 144, 4, 4, 58⟩,
  ⟨506, 146, 4, 4, 72⟩,
  ⟨506, 160, 4, 6, 58⟩,
  ⟨506, 162, 3, 6, 72⟩,
  ⟨506, 168, 3, 7, 72⟩,
  ⟨506, 170, 3, 7, 80⟩,
  ⟨506, 176, 3, 7, 72⟩,
  ⟨506, 178, 3, 7, 80⟩,
  ⟨506, 192, 4, 6, 58⟩,
  ⟨506, 194, 3, 6, 72⟩,
  ⟨506, 200, 3, 7, 72⟩,
  ⟨506, 202, 3, 7, 80⟩,
  ⟨506, 208, 3, 7, 72⟩,
  ⟨506, 210, 3, 7, 80⟩,
  ⟨506, 224, 2, 8, 68⟩,
  ⟨506, 226, 2, 8, 76⟩,
  ⟨506, 232, 2, 8, 76⟩,
  ⟨506, 234, 2, 10, 82⟩,
  ⟨506, 240, 2, 8, 76⟩,
  ⟨506, 242, 2, 10, 82⟩,
  ⟨506, 256, 4, 4, 36⟩,
  ⟨506, 258, 4, 4, 56⟩,
  ⟨506, 264, 4, 4, 58⟩,
  ⟨506, 266, 4, 4, 72⟩,
  ⟨506, 272, 4, 4, 58⟩,
  ⟨506, 274, 4, 4, 72⟩,
  ⟨506, 288, 4, 6, 58⟩,
  ⟨506, 290, 3, 6, 72⟩,
  ⟨506, 296, 3, 7, 72⟩,
  ⟨506, 298, 3, 7, 80⟩,
  ⟨506, 304, 3, 7, 72⟩,
  ⟨506, 306, 3, 7, 80⟩,
  ⟨506, 320, 4, 6, 58⟩,
  ⟨506, 322, 3, 6, 72⟩,
  ⟨506, 328, 3, 7, 72⟩,
  ⟨506, 330, 3, 7, 80⟩,
  ⟨506, 336, 3, 7, 72⟩,
  ⟨506, 338, 3, 7, 80⟩,
  ⟨506, 352, 2, 8, 68⟩,
  ⟨506, 354, 2, 8, 76⟩,
  ⟨506, 360, 2, 8, 76⟩,
  ⟨506, 362, 2, 10, 82⟩,
  ⟨506, 368, 2, 8, 76⟩,
  ⟨506, 370, 2, 10, 82⟩,
  ⟨506, 384, 4, 6, 58⟩,
  ⟨506, 386, 3, 6, 72⟩,
  ⟨506, 392, 3, 7, 72⟩,
  ⟨506, 394, 3, 7, 80⟩,
  ⟨506, 400, 3, 7, 72⟩,
  ⟨506, 402, 3, 7, 80⟩,
  ⟨506, 416, 2, 8, 68⟩,
  ⟨506, 418, 2, 8, 76⟩,
  ⟨506, 424, 2, 8, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange506J0Keys : erdos1011PriceS9A6L5EdgeRange506J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange506J0Domain 506 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange506J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange506J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange506J0 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 426)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange506J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange506J0Keys erdos1011PriceS9A6L5EdgeRange506J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange506J0
