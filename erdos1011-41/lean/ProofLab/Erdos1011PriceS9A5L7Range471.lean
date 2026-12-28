import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range471Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 4, 4, 36⟩,
  ⟨471, 2, 4, 4, 36⟩,
  ⟨471, 4, 4, 2, 36⟩,
  ⟨471, 5, 4, 4, 58⟩,
  ⟨471, 16, 4, 0, 34⟩,
  ⟨471, 17, 4, 4, 56⟩,
  ⟨471, 18, 4, 4, 56⟩,
  ⟨471, 20, 4, 2, 56⟩,
  ⟨471, 21, 4, 4, 72⟩,
  ⟨471, 64, 4, 2, 36⟩,
  ⟨471, 66, 4, 4, 58⟩,
  ⟨471, 68, 4, 4, 56⟩,
  ⟨471, 80, 4, 2, 56⟩,
  ⟨471, 82, 4, 4, 72⟩,
  ⟨471, 84, 4, 4, 70⟩,
  ⟨471, 128, 4, 4, 36⟩,
  ⟨471, 129, 4, 6, 58⟩,
  ⟨471, 130, 4, 6, 58⟩,
  ⟨471, 132, 4, 4, 58⟩,
  ⟨471, 133, 3, 7, 72⟩,
  ⟨471, 144, 4, 4, 56⟩,
  ⟨471, 145, 3, 6, 71⟩,
  ⟨471, 146, 3, 6, 71⟩,
  ⟨471, 148, 4, 4, 72⟩,
  ⟨471, 149, 3, 7, 80⟩,
  ⟨471, 192, 4, 4, 58⟩,
  ⟨471, 194, 3, 7, 72⟩,
  ⟨471, 196, 4, 6, 72⟩,
  ⟨471, 208, 4, 4, 72⟩,
  ⟨471, 210, 3, 7, 80⟩,
  ⟨471, 212, 4, 6, 80⟩,
  ⟨471, 256, 4, 4, 36⟩,
  ⟨471, 257, 4, 6, 58⟩,
  ⟨471, 258, 4, 6, 58⟩,
  ⟨471, 260, 4, 4, 58⟩,
  ⟨471, 261, 3, 7, 72⟩,
  ⟨471, 272, 4, 4, 56⟩,
  ⟨471, 273, 3, 6, 71⟩,
  ⟨471, 274, 3, 6, 71⟩,
  ⟨471, 276, 4, 4, 72⟩,
  ⟨471, 277, 3, 7, 80⟩,
  ⟨471, 320, 4, 4, 58⟩,
  ⟨471, 322, 3, 7, 72⟩,
  ⟨471, 324, 4, 6, 72⟩,
  ⟨471, 336, 4, 4, 72⟩,
  ⟨471, 338, 3, 7, 80⟩,
  ⟨471, 340, 4, 6, 80⟩,
  ⟨471, 384, 3, 7, 57⟩,
  ⟨471, 385, 2, 8, 64⟩,
  ⟨471, 386, 2, 8, 64⟩,
  ⟨471, 388, 2, 8, 68⟩,
  ⟨471, 389, 2, 8, 72⟩,
  ⟨471, 400, 3, 6, 70⟩,
  ⟨471, 401, 2, 8, 72⟩,
  ⟨471, 402, 2, 8, 72⟩,
  ⟨471, 404, 2, 8, 76⟩,
  ⟨471, 405, 2, 8, 78⟩,
  ⟨471, 448, 2, 8, 68⟩,
  ⟨471, 450, 2, 8, 72⟩,
  ⟨471, 452, 2, 8, 72⟩,
  ⟨471, 464, 2, 8, 76⟩,
  ⟨471, 466, 2, 8, 78⟩,
  ⟨471, 468, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range471Keys : erdos1011PriceS9A5L7Range471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range471Domain 471 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range471Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 472) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range471Keys erdos1011PriceS9A5L7Range471Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range471
