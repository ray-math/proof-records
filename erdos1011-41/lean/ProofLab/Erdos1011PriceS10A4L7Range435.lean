import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range435Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 8, 6, 46⟩,
  ⟨435, 2, 6, 6, 48⟩,
  ⟨435, 16, 6, 6, 48⟩,
  ⟨435, 17, 6, 6, 74⟩,
  ⟨435, 18, 6, 8, 72⟩,
  ⟨435, 32, 8, 6, 46⟩,
  ⟨435, 33, 6, 6, 76⟩,
  ⟨435, 34, 6, 6, 74⟩,
  ⟨435, 128, 6, 8, 46⟩,
  ⟨435, 129, 6, 8, 72⟩,
  ⟨435, 130, 6, 8, 70⟩,
  ⟨435, 144, 6, 8, 70⟩,
  ⟨435, 145, 6, 8, 84⟩,
  ⟨435, 146, 6, 8, 82⟩,
  ⟨435, 160, 6, 8, 72⟩,
  ⟨435, 161, 6, 8, 86⟩,
  ⟨435, 162, 6, 8, 84⟩,
  ⟨435, 256, 6, 8, 46⟩,
  ⟨435, 257, 6, 8, 72⟩,
  ⟨435, 258, 6, 8, 70⟩,
  ⟨435, 272, 6, 8, 70⟩,
  ⟨435, 273, 6, 8, 84⟩,
  ⟨435, 274, 6, 8, 82⟩,
  ⟨435, 288, 6, 8, 72⟩,
  ⟨435, 289, 6, 8, 86⟩,
  ⟨435, 290, 6, 8, 84⟩,
  ⟨435, 384, 6, 8, 68⟩,
  ⟨435, 385, 6, 8, 82⟩,
  ⟨435, 386, 4, 8, 78⟩,
  ⟨435, 400, 4, 8, 78⟩,
  ⟨435, 401, 4, 8, 78⟩,
  ⟨435, 402, 4, 8, 72⟩,
  ⟨435, 416, 6, 8, 82⟩,
  ⟨435, 417, 4, 8, 84⟩,
  ⟨435, 418, 4, 8, 78⟩,
  ⟨436, 4, 8, 6, 38⟩,
  ⟨436, 16, 8, 6, 40⟩,
  ⟨436, 20, 8, 8, 64⟩,
  ⟨436, 32, 8, 8, 40⟩,
  ⟨436, 36, 8, 8, 64⟩,
  ⟨436, 128, 8, 8, 40⟩,
  ⟨436, 132, 8, 8, 64⟩,
  ⟨436, 144, 8, 8, 64⟩,
  ⟨436, 148, 8, 8, 72⟩,
  ⟨436, 160, 6, 8, 64⟩,
  ⟨436, 164, 6, 8, 72⟩,
  ⟨436, 256, 8, 8, 40⟩,
  ⟨436, 260, 8, 8, 64⟩,
  ⟨436, 272, 8, 8, 64⟩,
  ⟨436, 276, 8, 8, 72⟩,
  ⟨436, 288, 6, 8, 64⟩,
  ⟨436, 292, 6, 8, 72⟩,
  ⟨436, 384, 6, 8, 58⟩,
  ⟨436, 388, 6, 8, 66⟩,
  ⟨436, 400, 6, 8, 64⟩,
  ⟨436, 404, 6, 8, 60⟩,
  ⟨436, 416, 6, 8, 62⟩,
  ⟨436, 420, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range435Keys : erdos1011PriceS10A4L7Range435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range435Domain 435 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range435Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range435Keys erdos1011PriceS10A4L7Range435Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range435
