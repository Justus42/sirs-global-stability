"""The table of section 1 in raw rates."""


def row(al, ka, ga, nu, de, mu):
    Gam = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    a = (ka >= ga) & (de * (ka - nu) <= Gam * (nu + mu + de))
    b = (ka < ga) & (ka <= nu) & (ka + de <= al + ga) & ((5 * de <= 6 * (nu + mu)) | ((de <= 2 * (nu + mu)) & (50 * de <= al + ga + mu)))
    return a, b


def old(al, ka, ga, nu, de, mu):
    if ka == ga:
        return "equal"
    if nu <= ka < ga:
        return "I"
    if nu < ga < ka and de * (ka - nu) < (ga - nu) * (al + ka - nu):
        return "II"
