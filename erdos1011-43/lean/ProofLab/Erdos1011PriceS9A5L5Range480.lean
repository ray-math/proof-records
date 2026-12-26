import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range480Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range480Table : List Erdos1011PriceWitness := [
  ⟨480, 32, 6, 6, 24⟩,
  ⟨480, 64, 6, 6, 24⟩,
  ⟨480, 96, 6, 8, 40⟩,
  ⟨480, 128, 6, 6, 24⟩,
  ⟨480, 160, 6, 8, 40⟩,
  ⟨480, 192, 6, 8, 40⟩,
  ⟨480, 224, 6, 10, 48⟩,
  ⟨480, 256, 6, 6, 24⟩,
  ⟨480, 288, 6, 8, 40⟩,
  ⟨480, 320, 6, 8, 40⟩,
  ⟨480, 352, 6, 10, 48⟩,
  ⟨480, 384, 6, 8, 40⟩,
  ⟨480, 416, 6, 10, 48⟩,
  ⟨480, 448, 6, 10, 48⟩,
  ⟨480, 480, 0, 10, 40⟩,
  ⟨481, 1, 6, 4, 28⟩,
  ⟨481, 32, 6, 6, 30⟩,
  ⟨481, 33, 6, 6, 48⟩,
  ⟨481, 64, 6, 6, 30⟩,
  ⟨481, 65, 6, 6, 48⟩,
  ⟨481, 96, 4, 8, 52⟩,
  ⟨481, 97, 4, 8, 60⟩,
  ⟨481, 128, 6, 6, 30⟩,
  ⟨481, 129, 6, 6, 48⟩,
  ⟨481, 160, 4, 8, 52⟩,
  ⟨481, 161, 4, 8, 60⟩,
  ⟨481, 192, 4, 8, 52⟩,
  ⟨481, 193, 4, 8, 60⟩,
  ⟨481, 224, 4, 8, 60⟩,
  ⟨481, 225, 4, 10, 62⟩,
  ⟨481, 256, 6, 6, 30⟩,
  ⟨481, 257, 6, 6, 48⟩,
  ⟨481, 288, 4, 8, 52⟩,
  ⟨481, 289, 4, 8, 60⟩,
  ⟨481, 320, 4, 8, 52⟩,
  ⟨481, 321, 4, 8, 60⟩,
  ⟨481, 352, 4, 8, 60⟩,
  ⟨481, 353, 4, 10, 62⟩,
  ⟨481, 384, 4, 8, 52⟩,
  ⟨481, 385, 4, 8, 60⟩,
  ⟨481, 416, 4, 8, 60⟩,
  ⟨481, 417, 4, 10, 62⟩,
  ⟨481, 448, 4, 8, 60⟩,
  ⟨481, 449, 4, 10, 62⟩,
  ⟨481, 480, 0, 10, 50⟩,
  ⟨481, 481, 0, 10, 50⟩,
  ⟨482, 2, 6, 4, 28⟩,
  ⟨482, 32, 6, 6, 30⟩,
  ⟨482, 34, 6, 6, 48⟩,
  ⟨482, 64, 6, 6, 30⟩,
  ⟨482, 66, 6, 6, 48⟩,
  ⟨482, 96, 4, 8, 52⟩,
  ⟨482, 98, 4, 8, 60⟩,
  ⟨482, 128, 6, 6, 30⟩,
  ⟨482, 130, 6, 6, 48⟩,
  ⟨482, 160, 4, 8, 52⟩,
  ⟨482, 162, 4, 8, 60⟩,
  ⟨482, 192, 4, 8, 52⟩,
  ⟨482, 194, 4, 8, 60⟩,
  ⟨482, 224, 4, 8, 60⟩,
  ⟨482, 226, 4, 10, 62⟩,
  ⟨482, 256, 6, 6, 30⟩,
  ⟨482, 258, 6, 6, 48⟩,
  ⟨482, 288, 4, 8, 52⟩,
  ⟨482, 290, 4, 8, 60⟩,
  ⟨482, 320, 4, 8, 52⟩,
  ⟨482, 322, 4, 8, 60⟩,
  ⟨482, 352, 4, 8, 60⟩,
  ⟨482, 354, 4, 10, 62⟩,
  ⟨482, 384, 4, 8, 52⟩,
  ⟨482, 386, 4, 8, 60⟩,
  ⟨482, 416, 4, 8, 60⟩,
  ⟨482, 418, 4, 10, 62⟩,
  ⟨482, 448, 4, 8, 60⟩,
  ⟨482, 450, 4, 10, 62⟩,
  ⟨482, 480, 0, 10, 50⟩,
  ⟨482, 482, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range480Keys : erdos1011PriceS9A5L5Range480Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range480Domain 480 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range480Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range480Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range480 {R J : Nat}
    (hR : 480 ≤ R ∧ R < 483) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range480Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range480Keys erdos1011PriceS9A5L5Range480Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range480
