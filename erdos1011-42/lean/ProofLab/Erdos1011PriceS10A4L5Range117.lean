import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range117Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 8, 8, 40⟩,
  ⟨117, 4, 8, 6, 40⟩,
  ⟨117, 5, 8, 8, 64⟩,
  ⟨117, 16, 8, 8, 40⟩,
  ⟨117, 20, 8, 8, 64⟩,
  ⟨117, 32, 8, 8, 40⟩,
  ⟨117, 33, 8, 8, 64⟩,
  ⟨117, 36, 8, 8, 64⟩,
  ⟨117, 37, 8, 8, 72⟩,
  ⟨117, 48, 8, 8, 64⟩,
  ⟨117, 52, 8, 8, 72⟩,
  ⟨117, 64, 8, 8, 40⟩,
  ⟨117, 65, 8, 8, 64⟩,
  ⟨117, 68, 8, 8, 64⟩,
  ⟨117, 69, 8, 8, 72⟩,
  ⟨117, 80, 8, 8, 64⟩,
  ⟨117, 84, 8, 8, 72⟩,
  ⟨117, 96, 8, 8, 64⟩,
  ⟨117, 97, 6, 8, 70⟩,
  ⟨117, 100, 8, 8, 72⟩,
  ⟨117, 101, 6, 8, 64⟩,
  ⟨117, 112, 6, 8, 70⟩,
  ⟨117, 116, 6, 8, 64⟩,
  ⟨118, 2, 8, 8, 40⟩,
  ⟨118, 4, 8, 8, 40⟩,
  ⟨118, 16, 8, 6, 40⟩,
  ⟨118, 18, 8, 8, 64⟩,
  ⟨118, 20, 8, 8, 64⟩,
  ⟨118, 32, 8, 8, 40⟩,
  ⟨118, 34, 8, 8, 64⟩,
  ⟨118, 36, 8, 8, 64⟩,
  ⟨118, 48, 8, 8, 64⟩,
  ⟨118, 50, 8, 8, 72⟩,
  ⟨118, 52, 8, 8, 72⟩,
  ⟨118, 64, 8, 8, 40⟩,
  ⟨118, 66, 8, 8, 64⟩,
  ⟨118, 68, 8, 8, 64⟩,
  ⟨118, 80, 8, 8, 64⟩,
  ⟨118, 82, 8, 8, 72⟩,
  ⟨118, 84, 8, 8, 72⟩,
  ⟨118, 96, 8, 8, 64⟩,
  ⟨118, 98, 6, 8, 70⟩,
  ⟨118, 100, 6, 8, 70⟩,
  ⟨118, 112, 8, 8, 72⟩,
  ⟨118, 114, 6, 8, 64⟩,
  ⟨118, 116, 6, 8, 64⟩,
  ⟨119, 1, 8, 8, 48⟩,
  ⟨119, 2, 8, 8, 48⟩,
  ⟨119, 4, 8, 6, 48⟩,
  ⟨119, 5, 8, 8, 80⟩,
  ⟨119, 16, 8, 6, 48⟩,
  ⟨119, 18, 8, 8, 80⟩,
  ⟨119, 20, 8, 8, 80⟩,
  ⟨119, 32, 8, 8, 48⟩,
  ⟨119, 33, 8, 8, 80⟩,
  ⟨119, 34, 8, 8, 80⟩,
  ⟨119, 36, 8, 8, 80⟩,
  ⟨119, 37, 6, 8, 96⟩,
  ⟨119, 48, 8, 8, 80⟩,
  ⟨119, 50, 6, 8, 96⟩,
  ⟨119, 52, 8, 8, 96⟩,
  ⟨119, 64, 8, 8, 48⟩,
  ⟨119, 65, 8, 8, 80⟩,
  ⟨119, 66, 8, 8, 80⟩,
  ⟨119, 68, 8, 8, 80⟩,
  ⟨119, 69, 6, 8, 96⟩,
  ⟨119, 80, 8, 8, 80⟩,
  ⟨119, 82, 6, 8, 96⟩,
  ⟨119, 84, 8, 8, 96⟩,
  ⟨119, 96, 8, 8, 80⟩,
  ⟨119, 97, 6, 8, 90⟩,
  ⟨119, 98, 6, 8, 90⟩,
  ⟨119, 100, 6, 8, 96⟩,
  ⟨119, 101, 6, 8, 90⟩,
  ⟨119, 112, 6, 8, 96⟩,
  ⟨119, 114, 6, 8, 90⟩,
  ⟨119, 116, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range117Keys : erdos1011PriceS10A4L5Range117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range117Domain 117 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range117Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range117Keys erdos1011PriceS10A4L5Range117Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range117
