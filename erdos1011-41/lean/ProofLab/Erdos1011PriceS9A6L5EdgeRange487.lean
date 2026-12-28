import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange487Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange487Table : List Erdos1011PriceWitness := [
  ⟨487, 1, 4, 2, 28⟩,
  ⟨487, 2, 4, 4, 28⟩,
  ⟨487, 4, 4, 2, 28⟩,
  ⟨487, 5, 3, 4, 48⟩,
  ⟨487, 32, 4, 4, 28⟩,
  ⟨487, 33, 3, 5, 50⟩,
  ⟨487, 34, 3, 5, 50⟩,
  ⟨487, 36, 3, 5, 50⟩,
  ⟨487, 37, 3, 5, 62⟩,
  ⟨487, 64, 4, 4, 28⟩,
  ⟨487, 65, 3, 5, 50⟩,
  ⟨487, 66, 3, 5, 50⟩,
  ⟨487, 68, 3, 5, 50⟩,
  ⟨487, 69, 3, 5, 62⟩,
  ⟨487, 96, 3, 5, 50⟩,
  ⟨487, 97, 3, 6, 65⟩,
  ⟨487, 98, 3, 7, 65⟩,
  ⟨487, 100, 3, 6, 65⟩,
  ⟨487, 101, 3, 7, 73⟩,
  ⟨487, 128, 4, 4, 28⟩,
  ⟨487, 129, 3, 5, 50⟩,
  ⟨487, 130, 3, 5, 50⟩,
  ⟨487, 132, 3, 5, 50⟩,
  ⟨487, 133, 3, 5, 62⟩,
  ⟨487, 160, 3, 5, 50⟩,
  ⟨487, 161, 3, 6, 65⟩,
  ⟨487, 162, 3, 7, 65⟩,
  ⟨487, 164, 3, 6, 65⟩,
  ⟨487, 165, 3, 7, 73⟩,
  ⟨487, 192, 3, 5, 50⟩,
  ⟨487, 193, 3, 6, 65⟩,
  ⟨487, 194, 3, 7, 65⟩,
  ⟨487, 196, 3, 6, 65⟩,
  ⟨487, 197, 3, 7, 73⟩,
  ⟨487, 224, 3, 7, 65⟩,
  ⟨487, 225, 2, 8, 76⟩,
  ⟨487, 226, 2, 8, 76⟩,
  ⟨487, 228, 2, 8, 76⟩,
  ⟨487, 229, 2, 10, 82⟩,
  ⟨487, 256, 4, 4, 28⟩,
  ⟨487, 257, 3, 5, 50⟩,
  ⟨487, 258, 3, 5, 50⟩,
  ⟨487, 260, 3, 5, 50⟩,
  ⟨487, 261, 3, 5, 62⟩,
  ⟨487, 288, 3, 5, 50⟩,
  ⟨487, 289, 3, 6, 65⟩,
  ⟨487, 290, 3, 7, 65⟩,
  ⟨487, 292, 3, 6, 65⟩,
  ⟨487, 293, 3, 7, 73⟩,
  ⟨487, 320, 3, 5, 50⟩,
  ⟨487, 321, 3, 6, 65⟩,
  ⟨487, 322, 3, 7, 65⟩,
  ⟨487, 324, 3, 6, 65⟩,
  ⟨487, 325, 3, 7, 73⟩,
  ⟨487, 352, 3, 7, 65⟩,
  ⟨487, 353, 2, 8, 76⟩,
  ⟨487, 354, 2, 8, 76⟩,
  ⟨487, 356, 2, 8, 76⟩,
  ⟨487, 357, 2, 10, 82⟩,
  ⟨487, 384, 3, 5, 50⟩,
  ⟨487, 385, 3, 6, 65⟩,
  ⟨487, 386, 3, 7, 65⟩,
  ⟨487, 388, 3, 6, 65⟩,
  ⟨487, 389, 3, 7, 73⟩,
  ⟨487, 416, 3, 7, 65⟩,
  ⟨487, 417, 2, 8, 76⟩,
  ⟨487, 418, 2, 8, 76⟩,
  ⟨487, 420, 2, 8, 76⟩,
  ⟨487, 421, 2, 10, 82⟩,
  ⟨487, 448, 3, 7, 65⟩,
  ⟨487, 449, 2, 8, 76⟩,
  ⟨487, 450, 2, 8, 76⟩,
  ⟨487, 452, 2, 8, 76⟩,
  ⟨487, 453, 2, 10, 82⟩,
  ⟨487, 480, 2, 10, 72⟩,
  ⟨487, 481, 0, 10, 76⟩,
  ⟨487, 482, 0, 10, 76⟩,
  ⟨487, 484, 0, 10, 76⟩,
  ⟨487, 485, 0, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange487Keys : erdos1011PriceS9A6L5EdgeRange487Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange487Domain 487 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange487Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange487Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange487 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 488) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange487Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange487Keys erdos1011PriceS9A6L5EdgeRange487Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange487
