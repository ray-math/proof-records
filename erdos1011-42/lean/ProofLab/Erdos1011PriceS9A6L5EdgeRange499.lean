import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange499Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange499Table : List Erdos1011PriceWitness := [
  ⟨499, 1, 4, 4, 28⟩,
  ⟨499, 2, 4, 2, 28⟩,
  ⟨499, 16, 4, 2, 28⟩,
  ⟨499, 18, 3, 4, 48⟩,
  ⟨499, 32, 4, 4, 28⟩,
  ⟨499, 33, 3, 5, 50⟩,
  ⟨499, 34, 3, 5, 50⟩,
  ⟨499, 48, 3, 5, 50⟩,
  ⟨499, 50, 3, 5, 62⟩,
  ⟨499, 64, 4, 4, 28⟩,
  ⟨499, 65, 3, 5, 50⟩,
  ⟨499, 66, 3, 5, 50⟩,
  ⟨499, 80, 3, 5, 50⟩,
  ⟨499, 82, 3, 5, 62⟩,
  ⟨499, 96, 3, 5, 50⟩,
  ⟨499, 97, 3, 7, 65⟩,
  ⟨499, 98, 3, 6, 65⟩,
  ⟨499, 112, 3, 6, 65⟩,
  ⟨499, 114, 3, 7, 73⟩,
  ⟨499, 128, 4, 4, 28⟩,
  ⟨499, 129, 3, 5, 50⟩,
  ⟨499, 130, 3, 5, 50⟩,
  ⟨499, 144, 3, 5, 50⟩,
  ⟨499, 146, 3, 5, 62⟩,
  ⟨499, 160, 3, 5, 50⟩,
  ⟨499, 161, 3, 7, 65⟩,
  ⟨499, 162, 3, 6, 65⟩,
  ⟨499, 176, 3, 6, 65⟩,
  ⟨499, 178, 3, 7, 73⟩,
  ⟨499, 192, 3, 5, 50⟩,
  ⟨499, 193, 3, 7, 65⟩,
  ⟨499, 194, 3, 6, 65⟩,
  ⟨499, 208, 3, 6, 65⟩,
  ⟨499, 210, 3, 7, 73⟩,
  ⟨499, 224, 3, 7, 65⟩,
  ⟨499, 225, 2, 8, 76⟩,
  ⟨499, 226, 2, 8, 76⟩,
  ⟨499, 240, 2, 8, 76⟩,
  ⟨499, 242, 2, 10, 82⟩,
  ⟨499, 256, 4, 4, 28⟩,
  ⟨499, 257, 3, 5, 50⟩,
  ⟨499, 258, 3, 5, 50⟩,
  ⟨499, 272, 3, 5, 50⟩,
  ⟨499, 274, 3, 5, 62⟩,
  ⟨499, 288, 3, 5, 50⟩,
  ⟨499, 289, 3, 7, 65⟩,
  ⟨499, 290, 3, 6, 65⟩,
  ⟨499, 304, 3, 6, 65⟩,
  ⟨499, 306, 3, 7, 73⟩,
  ⟨499, 320, 3, 5, 50⟩,
  ⟨499, 321, 3, 7, 65⟩,
  ⟨499, 322, 3, 6, 65⟩,
  ⟨499, 336, 3, 6, 65⟩,
  ⟨499, 338, 3, 7, 73⟩,
  ⟨499, 352, 3, 7, 65⟩,
  ⟨499, 353, 2, 8, 76⟩,
  ⟨499, 354, 2, 8, 76⟩,
  ⟨499, 368, 2, 8, 76⟩,
  ⟨499, 370, 2, 10, 82⟩,
  ⟨499, 384, 3, 5, 50⟩,
  ⟨499, 385, 3, 7, 65⟩,
  ⟨499, 386, 3, 6, 65⟩,
  ⟨499, 400, 3, 6, 65⟩,
  ⟨499, 402, 3, 7, 73⟩,
  ⟨499, 416, 3, 7, 65⟩,
  ⟨499, 417, 2, 8, 76⟩,
  ⟨499, 418, 2, 8, 76⟩,
  ⟨499, 432, 2, 8, 76⟩,
  ⟨499, 434, 2, 10, 82⟩,
  ⟨499, 448, 3, 7, 65⟩,
  ⟨499, 449, 2, 8, 76⟩,
  ⟨499, 450, 2, 8, 76⟩,
  ⟨499, 464, 2, 8, 76⟩,
  ⟨499, 466, 2, 10, 82⟩,
  ⟨499, 480, 2, 10, 72⟩,
  ⟨499, 481, 0, 10, 76⟩,
  ⟨499, 482, 0, 10, 76⟩,
  ⟨499, 496, 0, 10, 76⟩,
  ⟨499, 498, 0, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange499Keys : erdos1011PriceS9A6L5EdgeRange499Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange499Domain 499 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange499Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange499Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange499 {R J : Nat}
    (hR : 499 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange499Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange499Keys erdos1011PriceS9A6L5EdgeRange499Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange499
