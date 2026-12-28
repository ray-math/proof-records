import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range448Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 8, 8, 24⟩,
  ⟨448, 128, 8, 8, 24⟩,
  ⟨448, 192, 8, 8, 32⟩,
  ⟨448, 256, 8, 8, 24⟩,
  ⟨448, 320, 8, 8, 32⟩,
  ⟨448, 384, 8, 8, 32⟩,
  ⟨448, 448, 0, 8, 24⟩,
  ⟨449, 1, 8, 8, 32⟩,
  ⟨449, 64, 8, 8, 32⟩,
  ⟨449, 128, 8, 8, 32⟩,
  ⟨449, 129, 8, 8, 48⟩,
  ⟨449, 192, 8, 8, 48⟩,
  ⟨449, 256, 8, 8, 32⟩,
  ⟨449, 257, 8, 8, 48⟩,
  ⟨449, 320, 8, 8, 48⟩,
  ⟨449, 384, 8, 8, 48⟩,
  ⟨449, 385, 6, 8, 48⟩,
  ⟨449, 448, 6, 8, 48⟩,
  ⟨450, 2, 8, 6, 32⟩,
  ⟨450, 64, 8, 6, 32⟩,
  ⟨450, 66, 8, 8, 48⟩,
  ⟨450, 128, 8, 8, 32⟩,
  ⟨450, 130, 8, 8, 48⟩,
  ⟨450, 192, 8, 8, 48⟩,
  ⟨450, 194, 8, 8, 48⟩,
  ⟨450, 256, 8, 8, 32⟩,
  ⟨450, 258, 8, 8, 48⟩,
  ⟨450, 320, 8, 8, 48⟩,
  ⟨450, 322, 8, 8, 48⟩,
  ⟨450, 384, 6, 8, 44⟩,
  ⟨450, 386, 6, 8, 44⟩,
  ⟨450, 448, 6, 8, 44⟩,
  ⟨450, 450, 0, 8, 32⟩,
  ⟨451, 1, 8, 8, 40⟩,
  ⟨451, 2, 8, 6, 40⟩,
  ⟨451, 64, 8, 6, 40⟩,
  ⟨451, 66, 8, 8, 64⟩,
  ⟨451, 128, 8, 8, 40⟩,
  ⟨451, 129, 6, 8, 62⟩,
  ⟨451, 130, 8, 8, 64⟩,
  ⟨451, 192, 8, 8, 64⟩,
  ⟨451, 194, 6, 8, 72⟩,
  ⟨451, 256, 8, 8, 40⟩,
  ⟨451, 257, 6, 8, 62⟩,
  ⟨451, 258, 8, 8, 64⟩,
  ⟨451, 320, 8, 8, 64⟩,
  ⟨451, 322, 6, 8, 72⟩,
  ⟨451, 384, 6, 8, 62⟩,
  ⟨451, 385, 6, 8, 64⟩,
  ⟨451, 386, 6, 8, 68⟩,
  ⟨451, 448, 6, 8, 68⟩,
  ⟨451, 450, 6, 8, 62⟩,
  ⟨452, 4, 8, 8, 32⟩,
  ⟨452, 64, 8, 8, 32⟩,
  ⟨452, 68, 8, 8, 48⟩,
  ⟨452, 128, 8, 8, 32⟩,
  ⟨452, 132, 8, 8, 48⟩,
  ⟨452, 192, 8, 8, 48⟩,
  ⟨452, 196, 8, 8, 48⟩,
  ⟨452, 256, 8, 8, 32⟩,
  ⟨452, 260, 8, 8, 48⟩,
  ⟨452, 320, 8, 8, 48⟩,
  ⟨452, 324, 8, 8, 48⟩,
  ⟨452, 384, 6, 8, 48⟩,
  ⟨452, 388, 6, 8, 46⟩,
  ⟨452, 448, 6, 8, 46⟩,
  ⟨452, 452, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range448Keys : erdos1011PriceS10A4L7Range448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range448Domain 448 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range448Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range448Keys erdos1011PriceS10A4L7Range448Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range448
