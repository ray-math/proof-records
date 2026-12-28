import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range448Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 8, 6, 22⟩,
  ⟨448, 128, 8, 8, 24⟩,
  ⟨448, 192, 8, 8, 32⟩,
  ⟨448, 256, 8, 8, 24⟩,
  ⟨448, 320, 8, 8, 32⟩,
  ⟨448, 384, 6, 8, 28⟩,
  ⟨448, 448, 0, 8, 24⟩,
  ⟨449, 1, 6, 6, 28⟩,
  ⟨449, 64, 6, 6, 28⟩,
  ⟨449, 128, 6, 6, 28⟩,
  ⟨449, 129, 6, 8, 42⟩,
  ⟨449, 192, 6, 8, 42⟩,
  ⟨449, 256, 6, 6, 28⟩,
  ⟨449, 257, 6, 8, 42⟩,
  ⟨449, 320, 6, 8, 42⟩,
  ⟨449, 384, 6, 8, 40⟩,
  ⟨449, 385, 4, 8, 42⟩,
  ⟨449, 448, 4, 8, 42⟩,
  ⟨450, 2, 8, 4, 30⟩,
  ⟨450, 64, 8, 4, 30⟩,
  ⟨450, 66, 8, 6, 44⟩,
  ⟨450, 128, 6, 8, 32⟩,
  ⟨450, 130, 6, 8, 46⟩,
  ⟨450, 192, 6, 8, 46⟩,
  ⟨450, 194, 6, 8, 48⟩,
  ⟨450, 256, 6, 8, 32⟩,
  ⟨450, 258, 6, 8, 46⟩,
  ⟨450, 320, 6, 8, 46⟩,
  ⟨450, 322, 6, 8, 48⟩,
  ⟨450, 384, 4, 8, 36⟩,
  ⟨450, 386, 4, 8, 38⟩,
  ⟨450, 448, 4, 8, 38⟩,
  ⟨450, 450, 0, 8, 32⟩,
  ⟨451, 1, 6, 6, 30⟩,
  ⟨451, 2, 6, 4, 30⟩,
  ⟨451, 64, 6, 4, 30⟩,
  ⟨451, 66, 6, 6, 48⟩,
  ⟨451, 128, 6, 6, 30⟩,
  ⟨451, 129, 4, 8, 50⟩,
  ⟨451, 130, 6, 6, 50⟩,
  ⟨451, 192, 6, 6, 50⟩,
  ⟨451, 194, 4, 8, 60⟩,
  ⟨451, 256, 6, 6, 30⟩,
  ⟨451, 257, 4, 8, 50⟩,
  ⟨451, 258, 6, 6, 50⟩,
  ⟨451, 320, 6, 6, 50⟩,
  ⟨451, 322, 4, 8, 60⟩,
  ⟨451, 384, 4, 8, 50⟩,
  ⟨451, 385, 4, 8, 52⟩,
  ⟨451, 386, 4, 8, 56⟩,
  ⟨451, 448, 4, 8, 56⟩,
  ⟨451, 450, 4, 8, 54⟩,
  ⟨452, 4, 8, 6, 30⟩,
  ⟨452, 64, 8, 6, 30⟩,
  ⟨452, 68, 6, 6, 44⟩,
  ⟨452, 128, 6, 8, 30⟩,
  ⟨452, 132, 6, 8, 44⟩,
  ⟨452, 192, 6, 8, 44⟩,
  ⟨452, 196, 6, 8, 46⟩,
  ⟨452, 256, 6, 8, 30⟩,
  ⟨452, 260, 6, 8, 44⟩,
  ⟨452, 320, 6, 8, 44⟩,
  ⟨452, 324, 6, 8, 46⟩,
  ⟨452, 384, 4, 8, 40⟩,
  ⟨452, 388, 4, 8, 40⟩,
  ⟨452, 448, 4, 8, 40⟩,
  ⟨452, 452, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L7Range448Keys : erdos1011PriceS9A4L7Range448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range448Domain 448 5 := by decide +kernel

theorem erdos1011PriceS9A4L7Range448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range448Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range448Keys erdos1011PriceS9A4L7Range448Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range448
