import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange437Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 6, 4, 42⟩,
  ⟨437, 4, 6, 2, 40⟩,
  ⟨437, 5, 6, 4, 66⟩,
  ⟨437, 16, 6, 4, 42⟩,
  ⟨437, 20, 6, 4, 66⟩,
  ⟨437, 32, 6, 6, 42⟩,
  ⟨437, 33, 6, 6, 68⟩,
  ⟨437, 36, 6, 6, 66⟩,
  ⟨437, 37, 5, 6, 82⟩,
  ⟨437, 48, 6, 6, 68⟩,
  ⟨437, 52, 5, 6, 82⟩,
  ⟨437, 128, 6, 6, 42⟩,
  ⟨437, 129, 6, 6, 68⟩,
  ⟨437, 132, 6, 6, 66⟩,
  ⟨437, 133, 5, 6, 82⟩,
  ⟨437, 144, 6, 6, 68⟩,
  ⟨437, 148, 5, 6, 82⟩,
  ⟨437, 160, 4, 8, 64⟩,
  ⟨437, 161, 4, 8, 76⟩,
  ⟨437, 164, 4, 8, 76⟩,
  ⟨437, 165, 4, 8, 82⟩,
  ⟨437, 176, 4, 8, 76⟩,
  ⟨437, 180, 4, 8, 82⟩,
  ⟨437, 256, 6, 6, 42⟩,
  ⟨437, 257, 6, 6, 68⟩,
  ⟨437, 260, 6, 6, 66⟩,
  ⟨437, 261, 5, 6, 82⟩,
  ⟨437, 272, 6, 6, 68⟩,
  ⟨437, 276, 5, 6, 82⟩,
  ⟨437, 288, 4, 8, 64⟩,
  ⟨437, 289, 4, 8, 76⟩,
  ⟨437, 292, 4, 8, 76⟩,
  ⟨437, 293, 4, 8, 82⟩,
  ⟨437, 304, 4, 8, 76⟩,
  ⟨437, 308, 4, 8, 82⟩,
  ⟨437, 384, 4, 8, 64⟩,
  ⟨437, 385, 4, 8, 76⟩,
  ⟨437, 388, 4, 8, 76⟩,
  ⟨437, 389, 4, 8, 82⟩,
  ⟨437, 400, 4, 8, 76⟩,
  ⟨437, 404, 4, 8, 82⟩,
  ⟨437, 416, 3, 10, 70⟩,
  ⟨437, 417, 2, 10, 72⟩,
  ⟨437, 420, 2, 10, 74⟩,
  ⟨437, 421, 2, 10, 74⟩,
  ⟨437, 432, 2, 10, 72⟩,
  ⟨437, 436, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange437Keys : erdos1011PriceS9A6L5EdgeRange437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange437Domain 437 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange437Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange437Keys erdos1011PriceS9A6L5EdgeRange437Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange437
