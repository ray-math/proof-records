import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range480Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range480Table : List Erdos1011PriceWitness := [
  ⟨480, 32, 8, 8, 32⟩,
  ⟨480, 64, 8, 8, 32⟩,
  ⟨480, 128, 8, 8, 32⟩,
  ⟨480, 160, 8, 8, 48⟩,
  ⟨480, 192, 8, 8, 48⟩,
  ⟨480, 256, 8, 8, 32⟩,
  ⟨480, 288, 8, 8, 48⟩,
  ⟨480, 320, 8, 8, 48⟩,
  ⟨480, 384, 8, 8, 48⟩,
  ⟨480, 416, 6, 8, 48⟩,
  ⟨480, 448, 6, 8, 48⟩,
  ⟨481, 1, 8, 6, 40⟩,
  ⟨481, 32, 8, 6, 40⟩,
  ⟨481, 33, 8, 8, 64⟩,
  ⟨481, 64, 8, 8, 40⟩,
  ⟨481, 128, 8, 8, 40⟩,
  ⟨481, 129, 8, 8, 64⟩,
  ⟨481, 160, 8, 8, 64⟩,
  ⟨481, 161, 6, 8, 72⟩,
  ⟨481, 192, 6, 8, 62⟩,
  ⟨481, 256, 8, 8, 40⟩,
  ⟨481, 257, 8, 8, 64⟩,
  ⟨481, 288, 8, 8, 64⟩,
  ⟨481, 289, 6, 8, 72⟩,
  ⟨481, 320, 6, 8, 62⟩,
  ⟨481, 384, 6, 8, 62⟩,
  ⟨481, 385, 6, 8, 68⟩,
  ⟨481, 416, 6, 8, 68⟩,
  ⟨481, 417, 6, 8, 62⟩,
  ⟨481, 448, 6, 8, 64⟩,
  ⟨482, 2, 8, 6, 38⟩,
  ⟨482, 32, 8, 8, 40⟩,
  ⟨482, 34, 8, 8, 64⟩,
  ⟨482, 64, 8, 6, 40⟩,
  ⟨482, 66, 8, 8, 64⟩,
  ⟨482, 128, 8, 8, 40⟩,
  ⟨482, 130, 8, 8, 64⟩,
  ⟨482, 160, 6, 8, 64⟩,
  ⟨482, 162, 6, 8, 72⟩,
  ⟨482, 192, 8, 8, 64⟩,
  ⟨482, 194, 8, 8, 72⟩,
  ⟨482, 256, 8, 8, 40⟩,
  ⟨482, 258, 8, 8, 64⟩,
  ⟨482, 288, 6, 8, 64⟩,
  ⟨482, 290, 6, 8, 72⟩,
  ⟨482, 320, 8, 8, 64⟩,
  ⟨482, 322, 8, 8, 72⟩,
  ⟨482, 384, 6, 8, 58⟩,
  ⟨482, 386, 6, 8, 66⟩,
  ⟨482, 416, 6, 8, 62⟩,
  ⟨482, 418, 6, 8, 58⟩,
  ⟨482, 448, 6, 8, 64⟩,
  ⟨482, 450, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range480Keys : erdos1011PriceS10A4L7Range480Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range480Domain 480 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range480Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range480Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range480 {R J : Nat}
    (hR : 480 ≤ R ∧ R < 483) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range480Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range480Keys erdos1011PriceS10A4L7Range480Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range480
