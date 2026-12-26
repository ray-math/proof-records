import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range437Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 8, 4, 46⟩,
  ⟨437, 4, 8, 4, 46⟩,
  ⟨437, 5, 8, 6, 76⟩,
  ⟨437, 16, 8, 6, 48⟩,
  ⟨437, 17, 8, 6, 78⟩,
  ⟨437, 20, 8, 6, 80⟩,
  ⟨437, 21, 6, 6, 96⟩,
  ⟨437, 32, 8, 6, 48⟩,
  ⟨437, 33, 8, 6, 80⟩,
  ⟨437, 36, 8, 6, 78⟩,
  ⟨437, 37, 6, 6, 96⟩,
  ⟨437, 128, 8, 8, 48⟩,
  ⟨437, 129, 6, 8, 76⟩,
  ⟨437, 132, 6, 8, 76⟩,
  ⟨437, 133, 6, 8, 90⟩,
  ⟨437, 144, 6, 8, 74⟩,
  ⟨437, 145, 6, 8, 88⟩,
  ⟨437, 148, 6, 8, 88⟩,
  ⟨437, 149, 6, 8, 90⟩,
  ⟨437, 160, 6, 8, 74⟩,
  ⟨437, 161, 6, 8, 88⟩,
  ⟨437, 164, 6, 8, 88⟩,
  ⟨437, 165, 6, 8, 90⟩,
  ⟨437, 256, 8, 8, 48⟩,
  ⟨437, 257, 6, 8, 76⟩,
  ⟨437, 260, 6, 8, 76⟩,
  ⟨437, 261, 6, 8, 90⟩,
  ⟨437, 272, 6, 8, 74⟩,
  ⟨437, 273, 6, 8, 88⟩,
  ⟨437, 276, 6, 8, 88⟩,
  ⟨437, 277, 6, 8, 90⟩,
  ⟨437, 288, 6, 8, 74⟩,
  ⟨437, 289, 6, 8, 88⟩,
  ⟨437, 292, 6, 8, 88⟩,
  ⟨437, 293, 6, 8, 90⟩,
  ⟨437, 384, 6, 8, 68⟩,
  ⟨437, 385, 4, 8, 82⟩,
  ⟨437, 388, 4, 8, 82⟩,
  ⟨437, 389, 4, 8, 84⟩,
  ⟨437, 400, 4, 8, 74⟩,
  ⟨437, 401, 4, 8, 76⟩,
  ⟨437, 404, 4, 8, 76⟩,
  ⟨437, 416, 4, 8, 74⟩,
  ⟨437, 417, 4, 8, 76⟩,
  ⟨437, 420, 4, 8, 76⟩,
  ⟨438, 2, 6, 6, 48⟩,
  ⟨438, 4, 8, 6, 46⟩,
  ⟨438, 16, 8, 6, 46⟩,
  ⟨438, 18, 6, 6, 74⟩,
  ⟨438, 20, 6, 6, 76⟩,
  ⟨438, 32, 6, 6, 48⟩,
  ⟨438, 34, 6, 8, 72⟩,
  ⟨438, 36, 6, 6, 74⟩,
  ⟨438, 128, 6, 8, 46⟩,
  ⟨438, 130, 6, 8, 70⟩,
  ⟨438, 132, 6, 8, 72⟩,
  ⟨438, 144, 6, 8, 72⟩,
  ⟨438, 146, 6, 8, 84⟩,
  ⟨438, 148, 6, 8, 86⟩,
  ⟨438, 160, 6, 8, 70⟩,
  ⟨438, 162, 6, 8, 82⟩,
  ⟨438, 164, 6, 8, 84⟩,
  ⟨438, 256, 6, 8, 46⟩,
  ⟨438, 258, 6, 8, 70⟩,
  ⟨438, 260, 6, 8, 72⟩,
  ⟨438, 272, 6, 8, 72⟩,
  ⟨438, 274, 6, 8, 84⟩,
  ⟨438, 276, 6, 8, 86⟩,
  ⟨438, 288, 6, 8, 70⟩,
  ⟨438, 290, 6, 8, 82⟩,
  ⟨438, 292, 6, 8, 84⟩,
  ⟨438, 384, 6, 8, 68⟩,
  ⟨438, 386, 4, 8, 78⟩,
  ⟨438, 388, 6, 8, 82⟩,
  ⟨438, 400, 6, 8, 82⟩,
  ⟨438, 402, 4, 8, 78⟩,
  ⟨438, 404, 4, 8, 84⟩,
  ⟨438, 416, 4, 8, 78⟩,
  ⟨438, 418, 4, 8, 72⟩,
  ⟨438, 420, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range437Keys : erdos1011PriceS10A4L7Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range437Domain 437 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range437Keys erdos1011PriceS10A4L7Range437Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range437
