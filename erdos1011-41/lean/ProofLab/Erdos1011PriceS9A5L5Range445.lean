import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range445Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range445Table : List Erdos1011PriceWitness := [
  ⟨445, 1, 4, 2, 38⟩,
  ⟨445, 4, 4, 2, 38⟩,
  ⟨445, 5, 4, 4, 60⟩,
  ⟨445, 8, 4, 4, 38⟩,
  ⟨445, 9, 4, 4, 60⟩,
  ⟨445, 16, 4, 4, 38⟩,
  ⟨445, 20, 4, 4, 60⟩,
  ⟨445, 32, 4, 4, 38⟩,
  ⟨445, 33, 4, 4, 60⟩,
  ⟨445, 36, 4, 4, 60⟩,
  ⟨445, 37, 4, 6, 76⟩,
  ⟨445, 40, 4, 6, 60⟩,
  ⟨445, 41, 4, 6, 76⟩,
  ⟨445, 48, 4, 6, 60⟩,
  ⟨445, 52, 4, 6, 76⟩,
  ⟨445, 128, 4, 4, 38⟩,
  ⟨445, 129, 4, 4, 60⟩,
  ⟨445, 132, 4, 4, 60⟩,
  ⟨445, 133, 4, 6, 76⟩,
  ⟨445, 136, 4, 6, 60⟩,
  ⟨445, 137, 4, 6, 76⟩,
  ⟨445, 144, 4, 6, 60⟩,
  ⟨445, 148, 4, 6, 76⟩,
  ⟨445, 160, 4, 6, 60⟩,
  ⟨445, 161, 4, 6, 76⟩,
  ⟨445, 164, 4, 6, 76⟩,
  ⟨445, 165, 4, 8, 88⟩,
  ⟨445, 168, 3, 8, 76⟩,
  ⟨445, 169, 3, 8, 85⟩,
  ⟨445, 176, 3, 8, 76⟩,
  ⟨445, 180, 3, 8, 85⟩,
  ⟨445, 256, 4, 4, 38⟩,
  ⟨445, 257, 4, 4, 60⟩,
  ⟨445, 260, 4, 4, 60⟩,
  ⟨445, 261, 4, 6, 76⟩,
  ⟨445, 264, 4, 6, 60⟩,
  ⟨445, 265, 4, 6, 76⟩,
  ⟨445, 272, 4, 6, 60⟩,
  ⟨445, 276, 4, 6, 76⟩,
  ⟨445, 288, 4, 6, 60⟩,
  ⟨445, 289, 4, 6, 76⟩,
  ⟨445, 292, 4, 6, 76⟩,
  ⟨445, 293, 4, 8, 88⟩,
  ⟨445, 296, 3, 8, 76⟩,
  ⟨445, 297, 3, 8, 85⟩,
  ⟨445, 304, 3, 8, 76⟩,
  ⟨445, 308, 3, 8, 85⟩,
  ⟨445, 384, 4, 6, 60⟩,
  ⟨445, 385, 4, 6, 76⟩,
  ⟨445, 388, 4, 6, 76⟩,
  ⟨445, 389, 4, 8, 88⟩,
  ⟨445, 392, 3, 8, 76⟩,
  ⟨445, 393, 3, 8, 85⟩,
  ⟨445, 400, 3, 8, 76⟩,
  ⟨445, 404, 3, 8, 85⟩,
  ⟨445, 416, 3, 8, 74⟩,
  ⟨445, 417, 2, 8, 80⟩,
  ⟨445, 420, 2, 8, 80⟩,
  ⟨445, 421, 0, 10, 82⟩,
  ⟨445, 424, 2, 10, 80⟩,
  ⟨445, 425, 0, 10, 82⟩,
  ⟨445, 432, 2, 10, 80⟩,
  ⟨445, 436, 0, 10, 82⟩]

theorem erdos1011PriceS9A5L5Range445Keys : erdos1011PriceS9A5L5Range445Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range445Domain 445 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range445Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range445Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range445 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range445Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range445Keys erdos1011PriceS9A5L5Range445Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range445
