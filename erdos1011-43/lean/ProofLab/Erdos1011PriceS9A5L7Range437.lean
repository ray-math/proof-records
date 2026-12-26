import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range437Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 6, 2, 38⟩,
  ⟨437, 4, 6, 2, 38⟩,
  ⟨437, 5, 6, 4, 60⟩,
  ⟨437, 16, 6, 4, 40⟩,
  ⟨437, 17, 6, 4, 62⟩,
  ⟨437, 20, 6, 4, 64⟩,
  ⟨437, 21, 5, 4, 76⟩,
  ⟨437, 32, 6, 4, 40⟩,
  ⟨437, 33, 6, 4, 64⟩,
  ⟨437, 36, 6, 4, 62⟩,
  ⟨437, 37, 5, 4, 76⟩,
  ⟨437, 128, 6, 6, 40⟩,
  ⟨437, 129, 4, 6, 60⟩,
  ⟨437, 132, 4, 6, 60⟩,
  ⟨437, 133, 4, 6, 70⟩,
  ⟨437, 144, 4, 6, 60⟩,
  ⟨437, 145, 4, 6, 70⟩,
  ⟨437, 148, 4, 6, 72⟩,
  ⟨437, 149, 4, 6, 76⟩,
  ⟨437, 160, 4, 6, 60⟩,
  ⟨437, 161, 4, 6, 72⟩,
  ⟨437, 164, 4, 6, 70⟩,
  ⟨437, 165, 4, 6, 76⟩,
  ⟨437, 256, 6, 6, 40⟩,
  ⟨437, 257, 4, 6, 60⟩,
  ⟨437, 260, 4, 6, 60⟩,
  ⟨437, 261, 4, 6, 70⟩,
  ⟨437, 272, 4, 6, 60⟩,
  ⟨437, 273, 4, 6, 70⟩,
  ⟨437, 276, 4, 6, 72⟩,
  ⟨437, 277, 4, 6, 76⟩,
  ⟨437, 288, 4, 6, 60⟩,
  ⟨437, 289, 4, 6, 72⟩,
  ⟨437, 292, 4, 6, 70⟩,
  ⟨437, 293, 4, 6, 76⟩,
  ⟨437, 384, 3, 8, 54⟩,
  ⟨437, 385, 2, 8, 64⟩,
  ⟨437, 388, 2, 8, 64⟩,
  ⟨437, 389, 2, 8, 66⟩,
  ⟨437, 400, 2, 8, 60⟩,
  ⟨437, 401, 2, 8, 62⟩,
  ⟨437, 404, 2, 8, 66⟩,
  ⟨437, 405, 0, 10, 66⟩,
  ⟨437, 416, 2, 8, 60⟩,
  ⟨437, 417, 2, 8, 66⟩,
  ⟨437, 420, 2, 8, 62⟩,
  ⟨437, 421, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range437Keys : erdos1011PriceS9A5L7Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range437Domain 437 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range437Keys erdos1011PriceS9A5L7Range437Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range437
