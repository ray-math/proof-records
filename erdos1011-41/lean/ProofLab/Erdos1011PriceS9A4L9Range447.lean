import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range447Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range447Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 3, 3, 30⟩,
  ⟨447, 2, 3, 3, 30⟩,
  ⟨447, 4, 3, 3, 30⟩,
  ⟨447, 5, 3, 4, 51⟩,
  ⟨447, 8, 3, 3, 30⟩,
  ⟨447, 9, 3, 4, 50⟩,
  ⟨447, 10, 3, 4, 51⟩,
  ⟨447, 16, 3, 3, 30⟩,
  ⟨447, 17, 3, 4, 51⟩,
  ⟨447, 18, 3, 4, 51⟩,
  ⟨447, 20, 3, 5, 51⟩,
  ⟨447, 21, 2, 6, 64⟩,
  ⟨447, 32, 3, 1, 29⟩,
  ⟨447, 33, 3, 3, 49⟩,
  ⟨447, 34, 3, 3, 49⟩,
  ⟨447, 36, 3, 3, 49⟩,
  ⟨447, 37, 3, 5, 66⟩,
  ⟨447, 40, 3, 3, 49⟩,
  ⟨447, 41, 3, 4, 66⟩,
  ⟨447, 42, 3, 5, 66⟩,
  ⟨447, 128, 3, 1, 29⟩,
  ⟨447, 129, 3, 3, 49⟩,
  ⟨447, 130, 3, 3, 49⟩,
  ⟨447, 132, 3, 3, 49⟩,
  ⟨447, 133, 3, 5, 66⟩,
  ⟨447, 136, 3, 3, 49⟩,
  ⟨447, 137, 3, 4, 66⟩,
  ⟨447, 138, 3, 5, 66⟩,
  ⟨447, 144, 3, 3, 49⟩,
  ⟨447, 145, 2, 6, 66⟩,
  ⟨447, 146, 2, 4, 64⟩,
  ⟨447, 148, 2, 6, 66⟩,
  ⟨447, 149, 2, 6, 74⟩,
  ⟨447, 160, 3, 3, 49⟩,
  ⟨447, 161, 3, 4, 66⟩,
  ⟨447, 162, 3, 4, 65⟩,
  ⟨447, 164, 3, 4, 65⟩,
  ⟨447, 165, 3, 6, 78⟩,
  ⟨447, 168, 3, 4, 66⟩,
  ⟨447, 169, 3, 6, 78⟩,
  ⟨447, 170, 3, 6, 78⟩,
  ⟨447, 256, 3, 3, 30⟩,
  ⟨447, 258, 3, 5, 51⟩,
  ⟨447, 260, 3, 4, 51⟩,
  ⟨447, 264, 3, 4, 51⟩,
  ⟨447, 266, 2, 6, 64⟩,
  ⟨447, 272, 2, 6, 50⟩,
  ⟨447, 274, 2, 6, 60⟩,
  ⟨447, 276, 2, 6, 60⟩,
  ⟨447, 288, 3, 3, 49⟩,
  ⟨447, 290, 2, 6, 66⟩,
  ⟨447, 292, 2, 4, 64⟩,
  ⟨447, 296, 2, 6, 66⟩,
  ⟨447, 298, 2, 6, 74⟩,
  ⟨448, 64, 8, 6, 24⟩,
  ⟨448, 128, 6, 8, 24⟩,
  ⟨448, 256, 8, 6, 24⟩,
  ⟨448, 320, 8, 8, 32⟩,
  ⟨449, 1, 6, 6, 28⟩,
  ⟨449, 64, 6, 6, 28⟩,
  ⟨449, 65, 6, 6, 42⟩,
  ⟨449, 128, 6, 6, 28⟩,
  ⟨449, 129, 6, 8, 42⟩,
  ⟨449, 256, 6, 6, 28⟩,
  ⟨449, 320, 6, 8, 42⟩,
  ⟨450, 2, 8, 4, 30⟩,
  ⟨450, 64, 6, 6, 32⟩,
  ⟨450, 66, 6, 6, 44⟩,
  ⟨450, 128, 6, 8, 28⟩,
  ⟨450, 130, 6, 8, 42⟩,
  ⟨450, 256, 8, 6, 30⟩,
  ⟨450, 258, 6, 6, 46⟩,
  ⟨450, 320, 6, 6, 46⟩,
  ⟨450, 322, 6, 8, 48⟩]

theorem erdos1011PriceS9A4L9Range447Keys : erdos1011PriceS9A4L9Range447Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range447Domain 447 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range447Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range447Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range447 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 451) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range447Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range447Keys erdos1011PriceS9A4L9Range447Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range447
