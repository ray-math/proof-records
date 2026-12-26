import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range437Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range437Table : List Erdos1011PriceWitness := [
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
  ⟨437, 416, 3, 10, 68⟩,
  ⟨437, 417, 2, 10, 68⟩,
  ⟨437, 420, 0, 10, 72⟩,
  ⟨437, 421, 0, 10, 66⟩,
  ⟨437, 432, 2, 10, 68⟩,
  ⟨437, 436, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range437Keys : erdos1011PriceS9A5L5Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range437Domain 437 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range437Keys erdos1011PriceS9A5L5Range437Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range437
