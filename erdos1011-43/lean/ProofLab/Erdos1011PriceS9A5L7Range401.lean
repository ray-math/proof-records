import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range401Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 8, 6, 30⟩,
  ⟨401, 16, 8, 6, 30⟩,
  ⟨401, 17, 6, 6, 44⟩,
  ⟨401, 128, 6, 8, 30⟩,
  ⟨401, 129, 6, 8, 44⟩,
  ⟨401, 144, 6, 8, 44⟩,
  ⟨401, 145, 6, 8, 46⟩,
  ⟨401, 256, 6, 8, 30⟩,
  ⟨401, 257, 6, 8, 44⟩,
  ⟨401, 272, 6, 8, 44⟩,
  ⟨401, 273, 6, 8, 46⟩,
  ⟨401, 384, 4, 8, 44⟩,
  ⟨401, 385, 4, 10, 46⟩,
  ⟨401, 400, 4, 10, 46⟩,
  ⟨401, 401, 0, 10, 40⟩,
  ⟨402, 2, 8, 6, 30⟩,
  ⟨402, 16, 8, 6, 30⟩,
  ⟨402, 18, 6, 6, 44⟩,
  ⟨402, 128, 6, 8, 30⟩,
  ⟨402, 130, 6, 8, 44⟩,
  ⟨402, 144, 6, 8, 44⟩,
  ⟨402, 146, 6, 8, 46⟩,
  ⟨402, 256, 6, 8, 30⟩,
  ⟨402, 258, 6, 8, 44⟩,
  ⟨402, 272, 6, 8, 44⟩,
  ⟨402, 274, 6, 8, 46⟩,
  ⟨402, 384, 4, 8, 44⟩,
  ⟨402, 386, 4, 10, 46⟩,
  ⟨402, 400, 4, 10, 46⟩,
  ⟨402, 402, 0, 10, 40⟩,
  ⟨403, 1, 6, 6, 30⟩,
  ⟨403, 2, 6, 6, 30⟩,
  ⟨403, 16, 6, 4, 30⟩,
  ⟨403, 17, 6, 6, 48⟩,
  ⟨403, 18, 6, 6, 48⟩,
  ⟨403, 128, 6, 6, 30⟩,
  ⟨403, 129, 6, 6, 52⟩,
  ⟨403, 130, 6, 6, 52⟩,
  ⟨403, 144, 6, 6, 50⟩,
  ⟨403, 145, 4, 8, 60⟩,
  ⟨403, 146, 4, 8, 60⟩,
  ⟨403, 256, 6, 6, 30⟩,
  ⟨403, 257, 6, 6, 52⟩,
  ⟨403, 258, 6, 6, 52⟩,
  ⟨403, 272, 6, 6, 50⟩,
  ⟨403, 273, 4, 8, 60⟩,
  ⟨403, 274, 4, 8, 60⟩,
  ⟨403, 384, 4, 8, 50⟩,
  ⟨403, 385, 4, 8, 58⟩,
  ⟨403, 386, 4, 8, 58⟩,
  ⟨403, 400, 4, 8, 58⟩,
  ⟨403, 401, 4, 8, 60⟩,
  ⟨403, 402, 4, 8, 60⟩,
  ⟨404, 4, 8, 4, 30⟩,
  ⟨404, 16, 8, 4, 30⟩,
  ⟨404, 20, 8, 6, 44⟩,
  ⟨404, 128, 6, 8, 32⟩,
  ⟨404, 132, 6, 8, 46⟩,
  ⟨404, 144, 6, 8, 46⟩,
  ⟨404, 148, 6, 8, 48⟩,
  ⟨404, 256, 6, 8, 32⟩,
  ⟨404, 260, 6, 8, 46⟩,
  ⟨404, 272, 6, 8, 46⟩,
  ⟨404, 276, 6, 8, 48⟩,
  ⟨404, 384, 4, 10, 40⟩,
  ⟨404, 388, 4, 10, 44⟩,
  ⟨404, 400, 4, 10, 44⟩,
  ⟨404, 404, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range401Keys : erdos1011PriceS9A5L7Range401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range401Domain 401 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range401Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range401Keys erdos1011PriceS9A5L7Range401Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range401
