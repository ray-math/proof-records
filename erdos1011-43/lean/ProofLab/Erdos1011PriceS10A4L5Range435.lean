import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range435Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 8, 8, 48⟩,
  ⟨435, 2, 8, 6, 48⟩,
  ⟨435, 16, 8, 6, 48⟩,
  ⟨435, 18, 6, 8, 80⟩,
  ⟨435, 32, 8, 8, 48⟩,
  ⟨435, 33, 6, 8, 76⟩,
  ⟨435, 34, 6, 8, 78⟩,
  ⟨435, 48, 6, 8, 78⟩,
  ⟨435, 50, 6, 8, 90⟩,
  ⟨435, 128, 8, 8, 48⟩,
  ⟨435, 129, 6, 8, 76⟩,
  ⟨435, 130, 6, 8, 78⟩,
  ⟨435, 144, 6, 8, 78⟩,
  ⟨435, 146, 6, 8, 90⟩,
  ⟨435, 160, 6, 8, 76⟩,
  ⟨435, 161, 6, 8, 86⟩,
  ⟨435, 162, 6, 8, 88⟩,
  ⟨435, 176, 6, 8, 88⟩,
  ⟨435, 178, 6, 8, 88⟩,
  ⟨435, 256, 8, 8, 48⟩,
  ⟨435, 257, 6, 8, 76⟩,
  ⟨435, 258, 6, 8, 78⟩,
  ⟨435, 272, 6, 8, 78⟩,
  ⟨435, 274, 6, 8, 90⟩,
  ⟨435, 288, 6, 8, 76⟩,
  ⟨435, 289, 6, 8, 86⟩,
  ⟨435, 290, 6, 8, 88⟩,
  ⟨435, 304, 6, 8, 88⟩,
  ⟨435, 306, 6, 8, 88⟩,
  ⟨435, 384, 6, 8, 76⟩,
  ⟨435, 385, 6, 8, 86⟩,
  ⟨435, 386, 6, 8, 88⟩,
  ⟨435, 400, 6, 8, 88⟩,
  ⟨435, 402, 6, 8, 88⟩,
  ⟨435, 416, 6, 8, 86⟩,
  ⟨435, 417, 4, 8, 84⟩,
  ⟨435, 418, 6, 8, 86⟩,
  ⟨435, 432, 6, 8, 86⟩,
  ⟨436, 4, 8, 6, 40⟩,
  ⟨436, 16, 8, 6, 40⟩,
  ⟨436, 20, 8, 8, 64⟩,
  ⟨436, 32, 8, 8, 40⟩,
  ⟨436, 36, 8, 8, 64⟩,
  ⟨436, 48, 8, 8, 64⟩,
  ⟨436, 52, 8, 8, 72⟩,
  ⟨436, 128, 8, 8, 40⟩,
  ⟨436, 132, 8, 8, 64⟩,
  ⟨436, 144, 8, 8, 64⟩,
  ⟨436, 148, 8, 8, 72⟩,
  ⟨436, 160, 8, 8, 64⟩,
  ⟨436, 164, 8, 8, 72⟩,
  ⟨436, 176, 8, 8, 72⟩,
  ⟨436, 180, 8, 8, 64⟩,
  ⟨436, 256, 8, 8, 40⟩,
  ⟨436, 260, 8, 8, 64⟩,
  ⟨436, 272, 8, 8, 64⟩,
  ⟨436, 276, 8, 8, 72⟩,
  ⟨436, 288, 8, 8, 64⟩,
  ⟨436, 292, 8, 8, 72⟩,
  ⟨436, 304, 8, 8, 72⟩,
  ⟨436, 308, 8, 8, 64⟩,
  ⟨436, 384, 8, 8, 64⟩,
  ⟨436, 388, 8, 8, 72⟩,
  ⟨436, 400, 8, 8, 72⟩,
  ⟨436, 404, 8, 8, 64⟩,
  ⟨436, 416, 6, 8, 64⟩,
  ⟨436, 420, 4, 8, 58⟩,
  ⟨436, 432, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range435Keys : erdos1011PriceS10A4L5Range435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range435Domain 435 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range435Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range435Keys erdos1011PriceS10A4L5Range435Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range435
