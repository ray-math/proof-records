import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range488Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range488Table : List Erdos1011PriceWitness := [
  ⟨488, 8, 6, 4, 28⟩,
  ⟨488, 32, 6, 6, 30⟩,
  ⟨488, 40, 6, 6, 48⟩,
  ⟨488, 64, 6, 6, 30⟩,
  ⟨488, 72, 6, 6, 48⟩,
  ⟨488, 96, 4, 8, 52⟩,
  ⟨488, 104, 4, 8, 60⟩,
  ⟨488, 128, 6, 6, 30⟩,
  ⟨488, 136, 6, 6, 48⟩,
  ⟨488, 160, 4, 8, 52⟩,
  ⟨488, 168, 4, 8, 60⟩,
  ⟨488, 192, 4, 8, 52⟩,
  ⟨488, 200, 4, 8, 60⟩,
  ⟨488, 224, 4, 8, 60⟩,
  ⟨488, 232, 4, 10, 62⟩,
  ⟨488, 256, 6, 6, 30⟩,
  ⟨488, 264, 6, 6, 48⟩,
  ⟨488, 288, 4, 8, 52⟩,
  ⟨488, 296, 4, 8, 60⟩,
  ⟨488, 320, 4, 8, 52⟩,
  ⟨488, 328, 4, 8, 60⟩,
  ⟨488, 352, 4, 8, 60⟩,
  ⟨488, 360, 4, 10, 62⟩,
  ⟨488, 384, 4, 8, 52⟩,
  ⟨488, 392, 4, 8, 60⟩,
  ⟨488, 416, 4, 8, 60⟩,
  ⟨488, 424, 4, 10, 62⟩,
  ⟨488, 448, 4, 8, 60⟩,
  ⟨488, 456, 4, 10, 62⟩,
  ⟨488, 480, 0, 10, 50⟩,
  ⟨488, 488, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range488Keys : erdos1011PriceS9A5L5Range488Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range488Domain 488 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range488Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range488Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range488 {R J : Nat}
    (hR : 488 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range488Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range488Keys erdos1011PriceS9A5L5Range488Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range488
