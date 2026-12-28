import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range447Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range447Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 4, 4, 44⟩,
  ⟨447, 2, 4, 4, 44⟩,
  ⟨447, 4, 4, 4, 44⟩,
  ⟨447, 5, 4, 6, 70⟩,
  ⟨447, 8, 4, 4, 44⟩,
  ⟨447, 9, 4, 6, 70⟩,
  ⟨447, 10, 4, 6, 70⟩,
  ⟨447, 16, 4, 4, 44⟩,
  ⟨447, 17, 4, 6, 70⟩,
  ⟨447, 18, 4, 6, 70⟩,
  ⟨447, 20, 4, 6, 70⟩,
  ⟨447, 21, 4, 8, 92⟩,
  ⟨447, 32, 4, 2, 44⟩,
  ⟨447, 33, 4, 4, 70⟩,
  ⟨447, 34, 4, 4, 70⟩,
  ⟨447, 36, 4, 4, 70⟩,
  ⟨447, 37, 4, 6, 90⟩,
  ⟨447, 40, 4, 4, 70⟩,
  ⟨447, 41, 4, 6, 90⟩,
  ⟨447, 42, 4, 6, 90⟩,
  ⟨447, 128, 4, 2, 44⟩,
  ⟨447, 129, 4, 4, 70⟩,
  ⟨447, 130, 4, 4, 70⟩,
  ⟨447, 132, 4, 4, 70⟩,
  ⟨447, 133, 4, 6, 90⟩,
  ⟨447, 136, 4, 4, 70⟩,
  ⟨447, 137, 4, 6, 90⟩,
  ⟨447, 138, 4, 6, 90⟩,
  ⟨447, 144, 4, 4, 70⟩,
  ⟨447, 145, 4, 6, 90⟩,
  ⟨447, 146, 4, 6, 90⟩,
  ⟨447, 148, 4, 6, 90⟩,
  ⟨447, 149, 4, 8, 106⟩,
  ⟨447, 160, 4, 4, 70⟩,
  ⟨447, 161, 4, 6, 90⟩,
  ⟨447, 162, 4, 6, 90⟩,
  ⟨447, 164, 4, 6, 90⟩,
  ⟨447, 165, 4, 8, 106⟩,
  ⟨447, 168, 4, 6, 90⟩,
  ⟨447, 169, 4, 8, 106⟩,
  ⟨447, 170, 4, 8, 106⟩,
  ⟨447, 256, 4, 4, 44⟩,
  ⟨447, 258, 4, 6, 70⟩,
  ⟨447, 260, 4, 6, 70⟩,
  ⟨447, 264, 4, 6, 70⟩,
  ⟨447, 266, 4, 8, 92⟩,
  ⟨447, 272, 4, 6, 70⟩,
  ⟨447, 274, 3, 8, 92⟩,
  ⟨447, 276, 3, 8, 92⟩,
  ⟨447, 288, 4, 4, 70⟩,
  ⟨447, 290, 4, 6, 90⟩,
  ⟨447, 292, 4, 6, 90⟩,
  ⟨447, 296, 4, 6, 90⟩,
  ⟨447, 298, 4, 8, 106⟩,
  ⟨448, 64, 10, 8, 30⟩,
  ⟨448, 128, 8, 10, 30⟩,
  ⟨448, 256, 10, 8, 30⟩,
  ⟨448, 320, 10, 10, 40⟩,
  ⟨449, 1, 8, 8, 36⟩,
  ⟨449, 64, 8, 8, 36⟩,
  ⟨449, 65, 8, 8, 54⟩,
  ⟨449, 128, 8, 8, 36⟩,
  ⟨449, 129, 8, 10, 54⟩,
  ⟨449, 256, 8, 8, 36⟩,
  ⟨449, 320, 8, 10, 54⟩,
  ⟨450, 2, 10, 6, 38⟩,
  ⟨450, 64, 8, 8, 40⟩,
  ⟨450, 66, 8, 8, 56⟩,
  ⟨450, 128, 8, 10, 36⟩,
  ⟨450, 130, 8, 10, 54⟩,
  ⟨450, 256, 10, 8, 38⟩,
  ⟨450, 258, 8, 8, 58⟩,
  ⟨450, 320, 8, 8, 58⟩,
  ⟨450, 322, 8, 10, 60⟩]

theorem erdos1011PriceS10A5L9Range447Keys : erdos1011PriceS10A5L9Range447Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range447Domain 447 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range447Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range447Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range447 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 451) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range447Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range447Keys erdos1011PriceS10A5L9Range447Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range447
